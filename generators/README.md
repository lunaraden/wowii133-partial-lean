# Generators

These scripts produced the generated Lean in `src/LeanHuntNH5/`. They are here so that readers
can see how the case analyses were built. The Lean files are the proof; Lean checks them
without these scripts.

- `nh_split.py`: the search and the emitter. It runs a depth-first search over adjacency choices
  among named vertices (a centre `c`, parents `x1`, `x2`, `pa*`, `pb*`, two second-layer
  vertices `w1`, `w2` and their cross neighbours `a*`, `b*`). A branch closes when an induced
  path of the target length or a 4-cycle is forced. The tree is emitted as Lean lemmas, one
  `by_cases` per branch, split into a new lemma every `NHSPLIT` levels. Parameters are
  environment variables: `NHK` (cross neighbours per hub), `NHPL` (vertices in the forbidden
  induced path), `NHPROP=1` (4-cycle unit propagation), `NHSPLIT`, `NHEMIT=1` (emit Lean).
- `gen_wrapK.py`: emits the wrapper that derives the root facts from the hypotheses and calls the
  local lemma.
- `gen_path.py N`: emits the lemma that a list of `N` vertices with the right adjacencies is an
  induced path in the sense of formal-conjectures.
- `make_nh5mods.py`: splits the generated proof into `Base.lean` and `Part01.lean` to
  `Part12.lean` of about 70,000 lines each.

`nh5_local` came from `nh_split.py` with 5 cross neighbours per hub, a forbidden induced path on
9 vertices, propagation on, and a split every 11 levels. `nh4_local` came from the same script
with 4 and 8. The exact command lines were not recorded. Regenerating the files was not re-run
for this copy, and the scripts still contain paths from the original workspace
(`~/lean-hunt/work`). `make_nh5mods.py` also reads intermediate files that are not included here.
