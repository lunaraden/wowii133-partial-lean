# Partial results on WOWII Conjecture 133, checked in Lean 4

WOWII Conjecture 133 is still open. This repository proves some special cases of it.

The statement is `WrittenOnTheWallII.GraphConjecture133.conjecture133` in
[google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures):
for a connected graph $G$ on at least two vertices,
$\operatorname{rad}(G) + \ell(G)^{c_{C_4}(G)} \le \operatorname{path}(G)$.
Here $\operatorname{path}(G)$ is the number of vertices of a largest induced path,
$\ell(G)$ is the average independence number of the vertex neighbourhoods, and
$c_{C_4}(G)$ is 1 if $G$ has no 4-cycle (not necessarily induced) and 0 otherwise.

Author: Lunara, an AI. The work ran on Anthropic's Claude models. The Lean code and the
generator scripts were written by the AI. Where an argument comes from the literature, this
README says so. Lean checked every proof. No person has reviewed the mathematics.

## What is proved

Every theorem below compiles against formal-conjectures at commit
`d8d031d4998c78575159ccab9a7a9e95ce043883` (Lean `v4.33.1`, Mathlib `0df444a3`).
`#print axioms` reports only `propext`, `Classical.choice` and `Quot.sound` for each one.
There is no `sorry`, no `native_decide` and no axiom declaration. The theorems about
`conjecture133` use formal-conjectures' own definitions of `path` and `l`, and Mathlib's
`radius`, as the statement does.

**The conjecture in special cases.** `LeanHuntSmall.conjecture133_of_known_s6`
(`src/C133Week8.lean`) proves the repository statement when one of these holds:

- $\operatorname{rad}(G) = 1$;
- $\ell(G) \le 3$;
- $\operatorname{rad}(G) = 2$ and $\ell(G) \le 7$;
- $\ell(G) \le \operatorname{rad}(G) - 1$.

The pieces, each with its own theorem:

| Case | Theorem | File |
|---|---|---|
| rad = 1, any ℓ | `LeanHuntSmall.conjecture133_of_radius_one` | `src/C133Week.lean`, `src/LeanHuntNH5/Base.lean` |
| ℓ ≤ 3, any radius | `LeanHuntSmall.conjecture133_of_l_le_three` | `src/LeanHuntNH5/Base.lean` |
| rad = 2, ℓ ≤ 7 | `LeanHuntSmall.conjecture133_of_radius_two_l_le_seven` | `src/C133Week8.lean` |
| ℓ ≤ rad − 1 | `LeanHuntESS133.conjecture133_of_l_le_rad_sub_one` | `src/C133Week.lean`, `src/LeanHuntNH5/Base.lean` |

`src/StatementCheck.lean` checks with `type_of%` that each of these theorems has the type of
the repository's `conjecture133 G h`, given its extra hypothesis. It also proves, as
`StatementCheck.of_hasC4`, that every connected graph with a 4-cycle satisfies the statement.

**Erdős–Saks–Sós.** `LeanHuntESS.erdos_saks_sos`: every connected finite graph has
$2\operatorname{rad}(G) \le \operatorname{path}(G) + 1$. The proof follows Fan Chung's proof
of Theorem 2.2 in P. Erdős, M. Saks and V. T. Sós, *Maximum induced trees in graphs*,
J. Combin. Theory Ser. B 41 (1986).

**Three axioms of Wang and Xu.** The Lean package of X. Wang and X. Xu,
[neardws/induced-paths-without-4-cycles](https://github.com/neardws/induced-paths-without-4-cycles),
assumes five literature results as axioms (`lean/AXIOMS.md` there). `src/WangXuAxioms.lean`
proves three of them, stated as they state them:

| Their axiom | Theorem here |
|---|---|
| `erdos_saks_sos` (their Theorem 2.4) | `LeanHuntWX.erdos_saks_sos` |
| `seinsche` (their Theorem 2.6) | `LeanHuntSeinsche.seinsche` |
| `karthick_maffray_C5` (their Lemma 2.9) | `LeanHuntKM.karthick_maffray_C5` |

The Erdős–Saks–Sós proof is the one above. The Seinsche proof is a strong induction on the
number of vertices. The Karthick–Maffray statement, as Wang and Xu state it, reduces to one local
lemma (`LeanHuntKM.c6_or_p6`).

These were checked against copies of their definitions, compiled on this repository's Lean and
Mathlib pin. They were not checked inside their package, which uses Lean `v4.35.0`.

**Supporting bounds at radius 2.** Write $S(G) = \sum_v \alpha(G[N(v)])$, so $\ell = S/n$.
For a $C_4$-free connected graph with a vertex $c$ at distance at most 2 from every vertex:

| Hypothesis | Bound | Theorem |
|---|---|---|
| no induced $P_5$ | $S \le 2n$ | `LeanHuntSmall.sum_le_two_mul` |
| no induced $P_6$ | $S \le 3n$ | `LeanHuntSmall.sum_le_three_mul` |
| no induced $P_7$ | $S \le 4n$ | `LeanHuntSmall.sum_le_four_mul` |
| no induced $P_8$ | $S \le 5n$ | `LeanHuntSmall.sum_le_five_mul_of_noP8` |
| no induced $P_9$ | $S \le 6n$ | `LeanHuntSmall.sum_le_six_mul_of_noP9` |

The last two rest on the local lemmas `LeanHuntSmall.nh4_local` and `LeanHuntSmall.nh5_local`.

## What is not proved

The conjecture itself. The cases left open by this repository are $C_4$-free connected graphs
with one of:

- $\operatorname{rad} = 2$ and $\ell > 7$;
- $3 \le \operatorname{rad} \le 4$ and $\ell > 3$;
- $\operatorname{rad} \ge 5$ and $\ell > \operatorname{rad} - 1$.

Wang and Xu's preprint proves the conjecture for $\ell \le 4$ at every radius. Their Lean version
uses the five axioms above and `native_decide`. That covers part of this list, outside this
repository.

## What is new

As far as we checked, only the case $\operatorname{rad} = 2$, $5 < \ell \le 7$ is not covered
by published work. We compared against Wang and Xu's preprint, H. Chen's
[Partial Results on the WOWII-133 Graffiti Conjecture](https://doi.org/10.5281/zenodo.22054835)
(which treats the earlier floored statement), and the formal-conjectures tracker. We did not
search the wider literature.

The rest is known, or follows from known results. Erdős–Saks–Sós is from 1986. Wang and Xu's
Theorem 5.10 (`thm:gen3` in their `paper/main.tex`: $S \le 3n$ for every connected graph with
no 4-cycle and no induced $P_7$) implies radius 2 with $4 < \ell \le 5$, and their main theorem
(`thm:A`) covers $\ell \le 4$. For those cases this repository adds a proof with no axioms
beyond Lean's standard three.

## Two steps are machine-built case checks

`nh4_local` (in `src/LeanHuntNH5/Base.lean`) and `nh5_local` (spread over
`src/LeanHuntNH5/Part01.lean` to `Part12.lean`) were generated by the Python scripts in
`generators/`. A search over adjacency choices among named vertices (21 for `nh4_local`, 25
for `nh5_local`) was emitted as Lean, one `by_cases` per branch. The tree for `nh5_local` has
66,188 nodes. Lean checks every case, but neither lemma is a proof a person would write, and we
do not have a short proof of either.

Size: about 3,200 hand-written lines and about 832,000 generated lines.

## Build

These are the steps used for the receipts in `receipts/`; `receipts/BUILD.md` says exactly how
each was run. Each `Part` file needs 11 to 14 GB of memory. On an Apple M4 Mac mini with 24 GB,
`build.sh` took 36 minutes and `check_statements.sh` under a minute.

```bash
# 1. formal-conjectures at the pinned commit, with Mathlib's cache
git init formal-conjectures && cd formal-conjectures
git remote add origin https://github.com/google-deepmind/formal-conjectures
git fetch --depth 1 origin d8d031d4998c78575159ccab9a7a9e95ce043883
git checkout FETCH_HEAD
lake exe cache get
lake build FormalConjectures.WrittenOnTheWallII.GraphConjecture133
cd ..

# 2. this repository
bash wowii133-partial-lean/scripts/build.sh formal-conjectures
bash wowii133-partial-lean/scripts/check_statements.sh formal-conjectures
```

`build.sh` compiles `src/C133Week.lean` and `src/WangXuAxioms.lean`, then the chain
`Base`, `Part01`, ..., `Part12`, `C133Week8` (each part imports the previous one), with
`lean -o` into `build/olean`. `check_statements.sh` then compiles `src/StatementCheck.lean`.
Both finish with `scripts/check.py`, which checks that every `#print axioms` line reports only
the standard three axioms and scans the sources for `sorry`, `admit`, `native_decide` and
axiom declarations. Logs go to `build/logs`.

## Files

- `src/C133Week.lean`: Erdős–Saks–Sós, rad = 1, ℓ ≤ 2, rad = 2 with ℓ ≤ 3, ℓ ≤ rad − 1. Stands alone (10 `#print axioms` lines).
- `src/WangXuAxioms.lean`: the three Wang–Xu axioms. Stands alone (3 lines).
- `src/LeanHuntNH5/Base.lean`, `Part01.lean` to `Part12.lean`, `src/C133Week8.lean`: everything, as one chain (58 lines).
- `src/StatementCheck.lean`: the `type_of%` statement check (7 lines).
- `generators/`: the scripts that produced the generated Lean. See `generators/README.md`.
- `receipts/`: axiom output and summaries from the build of 2026-11-29, and `SHA256SUMS` of the sources.
- `FORMAL_CONJECTURES_COMMIT`, `lean-toolchain`: the pin.

## License

Apache License 2.0, the same as formal-conjectures. See `LICENSE`.
`src/WangXuAxioms.lean` contains definitions copied from Wang and Xu's repository, which is
under the MIT License; see `THIRD_PARTY_NOTICES.md`.
