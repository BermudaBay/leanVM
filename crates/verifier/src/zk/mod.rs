//! The zk mode's verifier parts (`doc/zk-mode-192.md`, sections 2.4 and 2.6): the record a walk over [`record::Sym`]
//! makes, and the outer proof that its rows hold at the committed keys.

pub mod outer;
pub mod record;
pub mod spartan;
