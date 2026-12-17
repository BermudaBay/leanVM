// Ported from trilitech/leanVM zk-mode (Arthur Breitman), MIT/Apache-2.0.

//! The record of a zk-mode verification (`doc/zk-mode-192.md`, section 2.4): the verifier's own code run over [`Sym`],
//! whose hidden values are nodes of a linear graph over the keys.
//!
//! - a scalar read while hidden is the node `c + key`, `c` the value sent;
//! - a public value stays a value, [`Sym::Const`];
//! - a linear step on hidden values is one new node, a constant plus at most two weighted terms;
//! - a product or an inverse of hidden values is an auxiliary value `v`, itself `c + key` for the `c` the proof sends
//!   after the main walk, and one row `a * b = v` or `a * v = 1`;
//! - an equality with a hidden side is one row `d * 1 = 0`.
//!
//! The rows are a rank-one system over the keys, and the record is a function of the proof's shape alone: whether a
//! value is hidden depends on where the protocol reads it, never on what it is, and nothing is merged or dropped by
//! value. The recorder is the thread's, for the duration of one walk ([`record`]).

use crate::VerifierError;
use crate::field::E;
use std::cell::RefCell;
use std::iter::{Product, Sum};
use std::ops::{Add, AddAssign, Mul, MulAssign};

/// A value of a recording walk: public, or a node of the record.
#[derive(Clone, Copy, Debug)]
pub enum Sym {
    Const(E),
    Node(u32),
}

/// A variable of the record, each a key of the key commitment: the `i`-th hidden scalar's pad, or the `j`-th auxiliary
/// value's.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Var {
    Hidden(u32),
    Aux(u32),
}

#[derive(Clone, Copy, Debug)]
enum Node {
    /// `constant + key(var)`.
    Var { var: Var, constant: E },
    /// `constant + a.1 node(a.0) + b.1 node(b.0)`.
    Lin {
        constant: E,
        a: (u32, E),
        b: Option<(u32, E)>,
    },
}

/// What an auxiliary value is.
#[derive(Clone, Copy, Debug)]
enum Aux {
    Product,
    Inverse,
}

/// A prover's keys, which make every node a value it knows.
#[derive(Clone, Debug, Default)]
pub struct Keys {
    pub hidden: Vec<E>,
    pub aux: Vec<E>,
}

impl Keys {
    fn of(&self, var: Var) -> E {
        match var {
            Var::Hidden(i) => self.hidden[i as usize],
            Var::Aux(j) => self.aux[j as usize],
        }
    }
}

/// One walk's record.
#[derive(Debug, Default)]
pub struct Recorder {
    nodes: Vec<Node>,
    /// The rows `a * b = c`, in the order they are made.
    rows: Vec<[Sym; 3]>,
    /// The auxiliary values' nodes and kinds, in the order they are made.
    aux: Vec<(u32, Aux)>,
    /// The hidden scalars read.
    hidden: usize,
    /// A walk of a proof made of zeros, to count: a public check never fails.
    dry: bool,
    /// A prover's keys and every node's value.
    keys: Option<Keys>,
    values: Vec<E>,
}

thread_local! {
    static RECORDER: RefCell<Option<Recorder>> = const { RefCell::new(None) };
}

fn with<R>(f: impl FnOnce(&mut Recorder) -> R) -> R {
    RECORDER.with(|recorder| f(recorder.borrow_mut().as_mut().expect("a recording walk")))
}

/// Run `walk` with a fresh recorder: `dry` for a count over a proof of zeros, `keys` for a prover's record, whose nodes
/// it evaluates. Returns the walk's result and the record.
pub fn record<R>(dry: bool, keys: Option<Keys>, walk: impl FnOnce() -> R) -> (R, Recorder) {
    let fresh = Recorder {
        dry,
        keys,
        ..Recorder::default()
    };
    /// Clears the recorder when the walk unwinds, so a panic leaves no walk behind.
    struct Reset;
    impl Drop for Reset {
        fn drop(&mut self) {
            RECORDER.with(|recorder| recorder.take());
        }
    }
    let previous = RECORDER.with(|recorder| recorder.replace(Some(fresh)));
    assert!(previous.is_none(), "one recording walk at a time");
    let reset = Reset;
    let result = walk();
    let recorder = RECORDER.with(|recorder| recorder.take()).expect("the walk's recorder");
    drop(reset);
    (result, recorder)
}

impl Recorder {
    fn push(&mut self, node: Node) -> Sym {
        if let Some(keys) = &self.keys {
            let value = match node {
                Node::Var { var, constant } => constant + keys.of(var),
                Node::Lin { constant, a, b } => {
                    let mut value = constant + self.values[a.0 as usize] * a.1;
                    if let Some(b) = b {
                        value += self.values[b.0 as usize] * b.1;
                    }
                    value
                }
            };
            self.values.push(value);
        }
        self.nodes.push(node);
        Sym::Node((self.nodes.len() - 1) as u32)
    }

    fn lin(&mut self, constant: E, a: (u32, E), b: Option<(u32, E)>) -> Sym {
        self.push(Node::Lin { constant, a, b })
    }

    /// A new auxiliary value of `kind` on `x` (and `y`, for a product) whose value, for a prover, is `x * y` or `1 / x`.
    fn aux(&mut self, kind: Aux, x: Sym, y: Sym) -> Sym {
        let j = self.aux.len() as u32;
        // A prover knows the value, and so the constant the proof will carry: the value plus its key.
        let constant = match &self.keys {
            Some(keys) => {
                let value = match kind {
                    Aux::Product => self.value(x) * self.value(y),
                    Aux::Inverse => self.value(x).inv(),
                };
                value + keys.aux[j as usize]
            }
            None => E::ZERO,
        };
        let node = self.push(Node::Var {
            var: Var::Aux(j),
            constant,
        });
        let Sym::Node(index) = node else { unreachable!() };
        self.aux.push((index, kind));
        node
    }

    /// The `key`-th hidden scalar, sent as `sent`.
    fn read_hidden(&mut self, sent: E, key: usize) -> Sym {
        assert_eq!(key, self.hidden, "hidden scalars are read in order");
        self.hidden += 1;
        self.push(Node::Var {
            var: Var::Hidden(key as u32),
            constant: sent,
        })
    }

    /// `left + right`.
    fn add(&mut self, left: Sym, right: Sym) -> Sym {
        match (left, right) {
            (Sym::Const(a), Sym::Const(b)) => Sym::Const(a + b),
            (Sym::Const(c), Sym::Node(n)) | (Sym::Node(n), Sym::Const(c)) => self.lin(c, (n, E::ONE), None),
            (Sym::Node(a), Sym::Node(b)) => self.lin(E::ZERO, (a, E::ONE), Some((b, E::ONE))),
        }
    }

    /// `sym * scalar`.
    fn scale(&mut self, sym: Sym, scalar: E) -> Sym {
        match sym {
            Sym::Const(a) => Sym::Const(a * scalar),
            Sym::Node(n) => self.lin(E::ZERO, (n, scalar), None),
        }
    }

    /// `left * right`: a constant scales; two nodes make a product and its row.
    fn mul(&mut self, left: Sym, right: Sym) -> Sym {
        match (left, right) {
            (Sym::Const(a), b) => self.scale(b, a),
            (a, Sym::Const(b)) => self.scale(a, b),
            _ => {
                let product = self.aux(Aux::Product, left, right);
                self.rows.push([left, right, product]);
                product
            }
        }
    }

    fn require_eq(&mut self, left: Sym, right: Sym, error: VerifierError) -> Result<(), VerifierError> {
        match (left, right) {
            (Sym::Const(a), Sym::Const(b)) => {
                if self.dry {
                    Ok(())
                } else {
                    crate::require(a == b, error)
                }
            }
            _ => {
                let difference = self.add(left, right);
                self.rows.push([difference, Sym::Const(E::ONE), Sym::Const(E::ZERO)]);
                Ok(())
            }
        }
    }

    fn require_nonzero(&mut self, value: Sym, error: VerifierError) -> Result<(), VerifierError> {
        match value {
            Sym::Const(a) => {
                if self.dry {
                    Ok(())
                } else {
                    crate::require(a != E::ZERO, error)
                }
            }
            Sym::Node(_) => {
                let inverse = self.aux(Aux::Inverse, value, value);
                self.rows.push([value, inverse, Sym::Const(E::ONE)]);
                Ok(())
            }
        }
    }

    fn value(&self, sym: Sym) -> E {
        match sym {
            Sym::Const(value) => value,
            Sym::Node(index) => self.values[index as usize],
        }
    }

    /// The hidden scalars read.
    pub fn hidden(&self) -> usize {
        self.hidden
    }

    /// The auxiliary values made.
    pub fn n_aux(&self) -> usize {
        self.aux.len()
    }

    /// The rows, in order.
    pub fn rows(&self) -> &[[Sym; 3]] {
        &self.rows
    }

    /// A prover's auxiliary values, which it sends hidden after the main walk.
    pub fn aux_values(&self) -> Vec<E> {
        let mut values = Vec::with_capacity(self.aux.len());
        let mut j = 0;
        while j < self.aux.len() {
            values.push(self.values[self.aux[j].0 as usize]);
            j += 1;
        }
        values
    }

    /// A prover's value of `sym`.
    pub fn evaluate(&self, sym: Sym) -> E {
        self.value(sym)
    }

    /// The `j`-th auxiliary value's sent value, read after the main walk.
    pub fn set_aux_sent(&mut self, j: usize, sent: E) {
        let index = self.aux[j].0 as usize;
        let Node::Var { constant, .. } = &mut self.nodes[index] else {
            unreachable!("an auxiliary value is a key node")
        };
        *constant = sent;
    }

    /// The pull-back of weights on the nodes onto the keys: `sum_n weight[n] node(n) = constant + sum_v key[v] key(v)`.
    /// Returns the keys' weights, by variable kind (hidden, auxiliary), and the constant.
    pub fn pull_back(&self, mut weights: Vec<E>) -> ([Vec<E>; 2], E) {
        assert_eq!(weights.len(), self.nodes.len());
        let mut keys = [vec![E::ZERO; self.hidden], vec![E::ZERO; self.aux.len()]];
        let mut constant = E::ZERO;
        let mut index = self.nodes.len();
        while index > 0 {
            index -= 1;
            let weight = weights[index];
            match self.nodes[index] {
                Node::Var { var, constant: c } => {
                    constant += weight * c;
                    let (kind, i) = match var {
                        Var::Hidden(i) => (0, i),
                        Var::Aux(j) => (1, j),
                    };
                    keys[kind][i as usize] += weight;
                }
                Node::Lin { constant: c, a, b } => {
                    constant += weight * c;
                    weights[a.0 as usize] += weight * a.1;
                    if let Some(b) = b {
                        weights[b.0 as usize] += weight * b.1;
                    }
                }
            }
        }
        (keys, constant)
    }

    /// How many nodes the record holds.
    pub fn n_nodes(&self) -> usize {
        self.nodes.len()
    }
}

/// The `key`-th hidden scalar, sent as `sent`.
pub(crate) fn hidden(sent: E, key: usize) -> Sym {
    with(|r| r.read_hidden(sent, key))
}

pub(crate) fn require_eq(left: Sym, right: Sym, error: VerifierError) -> Result<(), VerifierError> {
    with(|r| r.require_eq(left, right, error))
}

pub(crate) fn require_nonzero(value: Sym, error: VerifierError) -> Result<(), VerifierError> {
    with(|r| r.require_nonzero(value, error))
}

impl From<E> for Sym {
    fn from(value: E) -> Self {
        Sym::Const(value)
    }
}

impl Add for Sym {
    type Output = Sym;
    fn add(self, rhs: Sym) -> Sym {
        with(|r| r.add(self, rhs))
    }
}

impl AddAssign for Sym {
    fn add_assign(&mut self, rhs: Sym) {
        *self = *self + rhs;
    }
}

impl Mul<E> for Sym {
    type Output = Sym;
    fn mul(self, rhs: E) -> Sym {
        with(|r| r.scale(self, rhs))
    }
}

impl Mul for Sym {
    type Output = Sym;
    fn mul(self, rhs: Sym) -> Sym {
        with(|r| r.mul(self, rhs))
    }
}

impl MulAssign for Sym {
    fn mul_assign(&mut self, rhs: Sym) {
        *self = *self * rhs;
    }
}

impl Sum for Sym {
    fn sum<I: Iterator<Item = Self>>(iter: I) -> Self {
        iter.fold(Sym::Const(E::ZERO), Add::add)
    }
}

impl<'a> Sum<&'a Sym> for Sym {
    fn sum<I: Iterator<Item = &'a Sym>>(iter: I) -> Self {
        iter.copied().sum()
    }
}

impl Product for Sym {
    fn product<I: Iterator<Item = Self>>(iter: I) -> Self {
        iter.fold(Sym::Const(E::ONE), Mul::mul)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::value::Value;

    fn e(c: u64) -> E {
        E::new(c, c.rotate_left(17) ^ 0x55, c.rotate_left(41) ^ 0xAA)
    }

    /// A prover's record evaluates every node: a product, a square and an inverse make an auxiliary value and a row
    /// each, an equality a row; the rows hold at its values; and the pull-back of any weights is the weighted node
    /// values.
    #[test]
    fn rows_hold_and_pull_back_matches() {
        let keys = Keys {
            hidden: vec![e(11), e(12), e(13)],
            aux: vec![e(21), e(22), e(23)],
        };
        let (syms, recorder) = record(false, Some(keys), || {
            let x: Vec<Sym> = (0..3).map(|i| hidden(e(i + 1), i as usize)).collect();
            let a = x[0] * e(5) + x[1];
            let b = a * x[2] + Sym::Const(e(7));
            let c = b.square();
            require_nonzero(c, VerifierError::BusCountZero).unwrap();
            require_eq(b * e(3), b * e(3), VerifierError::BytecodeValue).unwrap();
            vec![a, b, c]
        });
        assert_eq!((recorder.hidden(), recorder.n_aux(), recorder.rows().len()), (3, 3, 4));
        for row in recorder.rows() {
            assert_eq!(
                recorder.evaluate(row[0]) * recorder.evaluate(row[1]),
                recorder.evaluate(row[2])
            );
        }
        let hidden_values: Vec<E> = (0..3).map(|i| e(i + 1) + e(11 + i)).collect();
        assert_eq!(recorder.evaluate(syms[0]), hidden_values[0] * e(5) + hidden_values[1]);
        let weights: Vec<E> = (0..recorder.n_nodes() as u64).map(|i| e(100 + i)).collect();
        let direct: E = (0..recorder.n_nodes()).map(|n| weights[n] * recorder.values[n]).sum();
        let (pulled, constant) = recorder.pull_back(weights);
        let all_keys = [vec![e(11), e(12), e(13)], vec![e(21), e(22), e(23)]];
        let via_keys: E = (pulled.iter().flatten())
            .zip(all_keys.iter().flatten())
            .map(|(&w, &k)| w * k)
            .sum::<E>()
            + constant;
        assert_eq!(direct, via_keys);
    }

    /// Test vectors for the extraction's differential check (`formal/Proofs/lean_vm/scripts/aeneas/diff.sh`): random
    /// walks of a prover's recorder, one call into it each, and what the record holds after (rows, node values,
    /// auxiliary values, a pull-back). Written to `$AENEAS_DIFF_DIR/record.txt`; run with `--ignored`.
    #[test]
    #[ignore]
    fn aeneas_vectors() {
        use std::fmt::Write;
        let Some(dir) = std::env::var_os("AENEAS_DIFF_DIR") else {
            return;
        };
        fn put(s: &mut String, x: E) {
            (0..3).for_each(|i| write!(s, " {}", x.limb(i).0).unwrap());
        }
        fn put_sym(s: &mut String, x: Sym) {
            match x {
                Sym::Const(c) => {
                    s.push_str(" 0");
                    put(s, c)
                }
                Sym::Node(n) => write!(s, " 1 {n}").unwrap(),
            }
        }
        struct X(u64);
        impl X {
            fn u(&mut self) -> u64 {
                self.0 ^= self.0 << 13;
                self.0 ^= self.0 >> 7;
                self.0 ^= self.0 << 17;
                self.0
            }
            fn e(&mut self) -> E {
                E::new(self.u(), self.u(), self.u())
            }
            /// A constant (`0`, `1` or `2` often, to meet `require_eq`'s other side) or a reference.
            fn operand(&mut self) -> (u64, u64, E) {
                match self.u() % 4 {
                    0 => (0, self.u(), E::new(self.u() % 3, 0, 0)),
                    _ => (1, self.u(), E::ZERO),
                }
            }
        }
        let mut x = X(0x9E37_79B9_7F4A_7C15);
        let mut text = String::new();
        for case in 0..32u64 {
            let n_hidden = 1 + (case % 4) as usize;
            let keys = Keys {
                hidden: (0..n_hidden).map(|_| x.e()).collect(),
                aux: (0..64).map(|_| x.e()).collect(),
            };
            let mut line = String::from("record");
            write!(line, " {n_hidden}").unwrap();
            keys.hidden.iter().chain(&keys.aux).for_each(|&k| put(&mut line, k));
            let n_ops = 4 + (x.u() % 28) as usize;
            let ops: Vec<_> = (0..n_ops)
                .map(|_| (x.u() % 6, x.operand(), x.operand(), x.e()))
                .collect();
            let (env, recorder) = record(false, Some(keys.clone()), || {
                let mut env: Vec<Sym> = Vec::new();
                let mut log = String::new();
                for &(kind, a, b, v) in &ops {
                    let read = |o: (u64, u64, E), log: &mut String| {
                        if o.0 == 1 && !env.is_empty() {
                            let i = (o.1 % env.len() as u64) as usize;
                            write!(log, " 1 {i}").unwrap();
                            env[i]
                        } else {
                            log.push_str(" 0");
                            put(log, o.2);
                            Sym::Const(o.2)
                        }
                    };
                    let hidden_read = with(|r| r.hidden);
                    if kind == 0 || env.is_empty() {
                        if hidden_read < n_hidden {
                            write!(log, " 0").unwrap();
                            put(&mut log, v);
                            env.push(hidden(v, hidden_read));
                        }
                        continue;
                    }
                    log.push_str(&format!(" {kind}"));
                    let a = read(a, &mut log);
                    match kind {
                        1 => {
                            let b = read(b, &mut log);
                            env.push(a + b)
                        }
                        2 => {
                            put(&mut log, v);
                            env.push(a * v)
                        }
                        3 => {
                            let b = read(b, &mut log);
                            env.push(a * b)
                        }
                        4 => {
                            let b = read(b, &mut log);
                            let ok = require_eq(a, b, VerifierError::BytecodeValue).is_ok();
                            write!(log, " {}", ok as u8).unwrap();
                        }
                        _ => {
                            let ok = require_nonzero(a, VerifierError::BusCountZero).is_ok();
                            write!(log, " {}", ok as u8).unwrap();
                        }
                    }
                }
                (env, log)
            });
            let (env, log) = env;
            write!(line, " {}{log} |", log.split_whitespace().count()).unwrap();
            let weights: Vec<E> = (0..recorder.n_nodes()).map(|_| x.e()).collect();
            write!(line, " {}", weights.len()).unwrap();
            weights.iter().for_each(|&w| put(&mut line, w));
            line.push_str(" |");
            write!(line, " {} {}", recorder.hidden(), recorder.rows().len()).unwrap();
            for row in recorder.rows() {
                row.iter().for_each(|&x| put_sym(&mut line, x));
            }
            write!(line, " {}", env.len()).unwrap();
            for &x in &env {
                put_sym(&mut line, x);
                put(&mut line, recorder.evaluate(x));
            }
            let aux = recorder.aux_values();
            write!(line, " {}", aux.len()).unwrap();
            aux.iter().for_each(|&x| put(&mut line, x));
            let ([h, a], c) = recorder.pull_back(weights);
            for v in [h, a] {
                write!(line, " {}", v.len()).unwrap();
                v.iter().for_each(|&x| put(&mut line, x));
            }
            put(&mut line, c);
            text.push_str(&line);
            text.push('\n');
        }
        std::fs::write(std::path::Path::new(&dir).join("record.txt"), text).unwrap();
    }
}
