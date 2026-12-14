//! The zk mode's stack weight (`doc/zk-mode-192.md` section 2.5), which a leanPCS weighted opening discharges.

use crate::ring_switch::{RingWeight, build_coordinate_weights, sample_map_challenges};
use crate::stack_open::{RingSwitchOpen, StackClaim};
use primitives::field::{F192, powers};
use primitives::multilinear::eq_table;
use primitives::transcript::ProverState;

/// The batched weight, dense over the `2^log_n` words: the ring switch's map sampled as the plain opening samples it,
/// then `extra` (the caller's own claim: its weight's first word and values), then one batching challenge whose powers
/// go to the ring claims, the point claims and `extra`, in that order. Returns the weight and `extra`'s power.
pub fn zk_weight(
    ps: &mut ProverState,
    log_n: usize,
    point_claims: &[StackClaim],
    ring: &RingSwitchOpen,
    before_lambda: impl FnOnce(&mut ProverState) -> (usize, Vec<F192>),
) -> (Vec<F192>, F192) {
    const CHUNK: usize = 1 << 12;
    let phi = build_coordinate_weights(&sample_map_challenges(ps));
    let (extra_at, extra) = before_lambda(ps);
    let lambdas = powers(ps.sample(), ring.claims.len() + point_claims.len() + 1);
    let mut dense = vec![F192::ZERO; 1 << log_n];
    for (claim, &lambda) in ring.claims.iter().zip(&lambdas) {
        let fold = RingWeight::new(phi.map(|w| lambda * w), claim.suffix_point.clone()).fold();
        let window = &mut dense[ring.offset..][..1 << claim.suffix_point.len()];
        parallel::chunks_mut(window, CHUNK, |c, out| fold.add_chunk(c * CHUNK, out));
    }
    for (StackClaim::Point { offset, low_point, .. }, &lambda) in point_claims.iter().zip(&lambdas[ring.claims.len()..])
    {
        let eq = eq_table(low_point);
        parallel::chunks_mut(&mut dense[*offset..][..eq.len()], CHUNK, |c, out| {
            for (d, &e) in out.iter_mut().zip(&eq[c * CHUNK..]) {
                *d += lambda * e;
            }
        });
    }
    let last = lambdas[lambdas.len() - 1];
    for (d, &e) in dense[extra_at..].iter_mut().zip(&extra) {
        *d += last * e;
    }
    (dense, last)
}
