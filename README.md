# ordering-leakage

Code accompanying *What the Realized Order Reveals: A Leakage Bound for Randomness-Fair,
Censorship-Evident Transaction Ordering* (WPPT 2026 abstract: [`paper/wppt2026.pdf`](paper/wppt2026.pdf)).

The paper defines ordering leakage resistance, a security game in which the adversary's view is cut at
the moment the realized transaction order is fixed and before any payload opens. It proves a leakage
lower bound for any mechanism whose inclusion decision responds to the fee, and measures both leakage
channels on Ethereum mainnet. This repository contains three independent pieces:

| Directory | Contents |
|---|---|
| [`code/`](code) | Measurement pipeline (Python and shell) that estimates the adversary's advantage on historical mempool and block data. |
| [`code/theory/`](code/theory) | Numerical checks (Python) of the theory: the frontier lemmas and the order-induced option bound. |
| [`code/lean/`](code/lean) | Lean 4 / Mathlib formalization of the finite, quantitative results. Results and caveats are in [`code/lean/REPORT.md`](code/lean/REPORT.md). |

The measurement is observational. No proposed ordering rule is simulated. The only synthetic objects
are null controls (a content-independent permutation of each block's included set, and a fee-blind
inclusion null), which exist so that the estimators can be shown to read zero when the order or the
inclusion carries no fee information.

## Data

The data is not included. Download it from:

| Data | Source | Files used |
|---|---|---|
| Public mempool | Flashbots mempool dumpster, <https://mempool-dumpster.flashbots.net/> | daily transaction-metadata CSV, `ethereum/mainnet/<YYYY-MM>/<YYYY-MM-DD>.csv.zip` (the CSV, not the parquet) |
| Blocks | Blockchair Ethereum dumps, <https://gz.blockchair.com/ethereum/> | `blockchair_ethereum_blocks_<YYYYMMDD>.tsv` |
| Transactions | Blockchair Ethereum dumps, <https://gz.blockchair.com/ethereum/> | `blockchair_ethereum_transactions_<YYYYMMDD>.tsv` |

Days used: 2024-03-19, 2024-03-20, 2024-03-21 and 2025-11-04, 2025-11-05, 2025-11-06. Together they
are roughly 13 GB.

## Measurement pipeline

Requires Python 3.10+ with pandas and numpy (`pip install -r requirements.txt`).

Place the downloaded files as `data/mempool/<YYYY-MM-DD>.csv`, `data/blocks/...tsv` and
`data/txs/...tsv`, then, for one window (here the 2024 window, named `congested`):

```bash
./code/extract_day.sh 20240319 2024-03-19          # once per day, about a minute each
python3 code/run_window.py --name congested --days 20240319 20240320 20240321 --step position
python3 code/run_window.py --name congested --days 20240319 20240320 20240321 --step candidates
python3 code/run_window.py --name congested --days 20240319 20240320 20240321 --step metrics
python3 code/finalize.py   --name congested --days 20240319 20240320 20240321
python3 code/inclusion_null.py --name congested --days 20240319 20240320 20240321 --positions
```

`--positions` needs `code/extract_positions.sh <YYYYMMDD>` for each day first (it reads the Blockchair
transaction dump directly from the `.tsv.gz`). Outputs are written to `results/<name>/`, which is
not tracked. `python3 code/ordering_leakage.py --selftest` runs the estimators against synthetic
mechanisms with known ground truth and should print `SELF-TEST PASSED`.

Two things to know before relying on a number:

- **The base fee is reconstructed, not read.** Blockchair's dumps carry no base-fee column. It is
  recovered per block as `(fee_total - reward) / gas_used`.
- **The inclusion estimator is confounded if used naively.** Asking, for every block a transaction
  was pending in, whether it was included there conditions on survival and biases the high-fee bins
  down. The reported estimates use each transaction's first candidacy under one slot old.

## Numerical checks of the theory

`code/theory/` needs numpy and scipy; run the scripts from inside that folder. See
[`code/theory/README.md`](code/theory/README.md) for what each script checks.

## Lean formalization

Lean 4.36.0 with Mathlib `fc4f59e` (tag `v4.36.0`). No `sorry` and no added axioms.

```bash
cd code/lean
lake exe cache get && lake build      # 3 to 5 minutes from a fresh clone
lake env lean Axioms.lean             # prints the axioms of every main theorem
```

`code/lean/REPORT.md` lists each formalized statement with its Lean name and status, the hypotheses
that were needed beyond the paper's statements, counterexamples proved in Lean, and the axioms.

## License

MIT, see [`LICENSE`](LICENSE).
