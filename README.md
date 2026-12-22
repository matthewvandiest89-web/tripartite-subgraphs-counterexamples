# Counterexamples to a conjecture on tripartite subgraphs of triangle-free graphs

Paper, Lean 4 formalisation and exact checks by Matthew Leroy van Diest (ORCID 0009-0004-7741-2537).

**Paper and archive:** [doi:10.5281/zenodo.25534666](https://doi.org/10.5281/zenodo.25534666)

**Related:** a counterexample to Conjecture 1.4 of the same article, [doi:10.5281/zenodo.25522033](https://doi.org/10.5281/zenodo.25522033),
[repository](https://github.com/matthewvandiest89-web/bcl-counterexample).

Balogh, Clemen and Lidický (European J. Combin. 121 (2024) 103841, [arXiv:2203.15764](https://arxiv.org/abs/2203.15764), Conjecture 2.1) conjectured that every triangle-free graph on n
vertices can be made 3-partite by deleting at most n^2/121 edges. This is false. Not peer reviewed.

| Statement | Hand proof | Exact computation | Lean 4 |
|---|---|---|---|
| D_3(Clebsch) = 3; blow-ups 3m^2; counterexample for every n >= 80 | yes | yes | yes |
| D_3(Higman-Sims) >= 135 | yes | yes | yes |
| D_3(Higman-Sims) >= 172 | reduction | certificate, three checkers | no |
| D_3(Higman-Sims) <= 182 (not shown to be the minimum) | - | explicit colouring | no |
| Clebsch with unequal classes: D_3 <= n^2/64; local maximum at equal weights | yes | yes | no |

The weaker bound 100 for Higman-Sims, enough for the disproof, follows from a known eigenvalue bound (van Dam and Sotirov 2016).

- `paper/` manuscript (PDF and LaTeX source)
- `lean/` formalisation, `axioms.log`, `build_and_nanoda.log`
- `certificate/` integer certificate `dual.json`, colourings `witnesses`, and their original checker
- `checks/` separately written checks with logs; `audit_hs.py` also computes an isomorphism between the graph in `certificate/` and the one in Lean,
  which number the vertices differently

## Reproduce
```
pip install -r requirements.txt && ./run_checks.sh
cd lean && lake exe cache get && lake build && lake env lean Axioms.lean
```
Independent type checker:
```
cd lean
export PATH="$(lean --print-prefix)/bin:$PATH"
lake env leanexport D3 -- $(grep -oE "print axioms D3\.\w+" Axioms.lean | awk '{print $3}') > d3.export
nanoda_bin nanoda.json
```
Expected: "Checked 14424 declarations with no typechecker errors". The message "Unable to print axioms" concerns printing only.

Used versions: Lean 4.37.0-rc2, Mathlib commit 0c200c9b54fe, lean4export 3.1.0, nanoda 0.4.31, Python 3.13.18, numpy 2.5.3, sympy 1.14.0, gcc 13.3.0.
`run_checks.sh` needs Bash 4 or later. The Lean build takes about 3 minutes and 6 GB of memory per process.

## Use of AI
The research was conducted with assistance from ChatGPT (OpenAI) and Claude (Anthropic); see the paper for the contributions.

## Licence
Code and data: [Apache License 2.0](LICENSE). Paper: CC BY 4.0.
