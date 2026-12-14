// Ported from trilitech/leanVM zk-mode (Arthur Breitman), MIT/Apache-2.0.

//! What the verifier computes on: [`E`] itself, or, in zk mode, [`Sym`], which records the checks on the hidden values
//! (`doc/zk-mode-192.md`, section 2.4). The functions that touch a value the prover sends are generic over [`Value`];
//! challenges and weights stay in [`E`].

use crate::VerifierError;
use crate::field::E;
use crate::layout::Table;
use crate::zk::record::{self, Sym};
use std::fmt::Debug;
use std::iter::{Product, Sum};
use std::ops::{Add, AddAssign, Mul, MulAssign};

pub trait Value:
    'static
    + Copy
    + Debug
    + Add<Output = Self>
    + AddAssign
    + Mul<Output = Self>
    + MulAssign
    + Mul<E, Output = Self>
    + Sum
    + Product
    + From<E>
{
    fn square(self) -> Self;
    /// `left == right`: compared in [`E`], a row of the record for [`Sym`].
    fn require_eq(left: Self, right: Self, error: VerifierError) -> Result<(), VerifierError>;
    /// `self != 0`: compared in [`E`], an inverse and its row for [`Sym`].
    fn require_nonzero(self, error: VerifierError) -> Result<(), VerifierError>;
    /// The value a scalar `sent` stands for: itself, or `sent` plus the `key`-th hidden key.
    fn read(sent: E, key: Option<usize>) -> Self;
    /// The table's constraints at its columns' values.
    fn constraints(table: &Table, columns: &[Self]) -> Vec<Self>;

    /// The ring switch's target `sum_i x^i Phi(s_i)`, `Phi` from its two rows `f`, `g` or its Frobenius
    /// `coefficients`: slice by slice, as the plain verifier computes it.
    fn ring_target(s: &[Self], f: &[E], g: &[E], _coefficients: &[E]) -> Self {
        crate::ring_switch::ring_target_slices(s, f, g)
    }
}

impl Value for E {
    fn square(self) -> Self {
        E::square(self)
    }

    fn require_eq(left: Self, right: Self, error: VerifierError) -> Result<(), VerifierError> {
        crate::require(left == right, error)
    }

    fn require_nonzero(self, error: VerifierError) -> Result<(), VerifierError> {
        crate::require(self != E::ZERO, error)
    }

    fn read(sent: E, _key: Option<usize>) -> Self {
        sent
    }

    fn constraints(table: &Table, columns: &[Self]) -> Vec<Self> {
        (table.constraints)(columns)
    }
}

impl Value for Sym {
    fn square(self) -> Self {
        self * self
    }

    fn require_eq(left: Self, right: Self, error: VerifierError) -> Result<(), VerifierError> {
        record::require_eq(left, right, error)
    }

    fn require_nonzero(self, error: VerifierError) -> Result<(), VerifierError> {
        record::require_nonzero(self, error)
    }

    fn read(sent: E, key: Option<usize>) -> Self {
        key.map_or(Sym::Const(sent), |key| record::hidden(sent, key))
    }

    fn constraints(table: &Table, columns: &[Self]) -> Vec<Self> {
        (table.recorded_constraints)(columns)
    }

    /// By Horner in squarings: 63 product rows instead of 672.
    fn ring_target(s: &[Self], _f: &[E], _g: &[E], coefficients: &[E]) -> Self {
        crate::ring_switch::ring_target_horner(s, coefficients)
    }
}
