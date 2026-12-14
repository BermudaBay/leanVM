//! `crates/lean_pcs/verifier`'s `ZK_WHIR_QUERIES` against the search they come from. The search runs only here, and
//! the prover and the verifier read the table.

mod search;

use lean_pcs_verifier::{MAX_VARIABLES, MIN_VARIABLES, zk_levels};
use verifier::{MAX_LOG_INV_RATE, MIN_LOG_INV_RATE};

/// Every admitted `(rate, log_n)`, rate first.
fn shapes() -> impl Iterator<Item = (usize, usize)> {
    (MIN_LOG_INV_RATE..=MAX_LOG_INV_RATE)
        .flat_map(|rate| (MIN_VARIABLES..=MAX_VARIABLES).map(move |log_n| (rate, log_n)))
}

/// A table's entries, per rate, per `log_n` in the window, each a list `[q,...]`.
fn entries(queries: impl Fn(usize, usize) -> Vec<usize>) -> Vec<Vec<String>> {
    (MIN_LOG_INV_RATE..=MAX_LOG_INV_RATE)
        .map(|rate| {
            (MIN_VARIABLES..=MAX_VARIABLES)
                .map(|log_n| {
                    let counts: Vec<String> = queries(rate, log_n).iter().map(usize::to_string).collect();
                    format!("[{}]", counts.join(","))
                })
                .collect()
        })
        .collect()
}

#[test]
fn whir_query_table_matches_the_search() {
    for (rate, log_n) in shapes() {
        let levels = search::levels(log_n, rate);
        assert_eq!(
            zk_levels(log_n, rate).map(|zk| zk.iter().map(|level| level.queries).collect()),
            Some(levels.iter().map(|lv| lv.queries).collect::<Vec<_>>()),
            "rate {rate}, log_n {log_n}: crates/lean_pcs/verifier's ZK_WHIR_QUERIES is stale, \
             regenerate it with print_whir_query_table"
        );
    }
}

/// Regenerates the rows the pin above checks, over `ZK_WHIR_QUERIES` in `crates/lean_pcs/verifier/src/whir.rs`.
/// `cargo test --release -p lean_pcs_verifier --test whir_table print_whir_query_table -- --ignored --nocapture`
#[test]
#[ignore = "manual table regeneration"]
fn print_whir_query_table() {
    let rows = entries(|rate, log_n| search::levels(log_n, rate).iter().map(|lv| lv.queries).collect());
    for row in &rows {
        let row: Vec<String> = row.iter().map(|entry| format!("&{entry}")).collect();
        println!("    [{}],", row.join(", "));
    }
}
