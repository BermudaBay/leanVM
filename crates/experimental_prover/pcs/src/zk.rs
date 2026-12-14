//! The zk mode's ring-switch map (`doc/zk-mode-192.md` section 2.5).

use crate::ring_switch::{build_coordinate_weights, sample_map_challenges};
use primitives::field::F192;
use primitives::transcript::ProverState;

/// The ring switch's map, sampled as the plain opening samples it: the images of the coordinate basis.
pub fn ring_map(ps: &mut ProverState) -> [F192; 192] {
    build_coordinate_weights(&sample_map_challenges(ps))
}
