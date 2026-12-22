# Provenance of the LeanLab files

`LeanLab/` is the import closure of `LeanLab.Ramare1995.Theorem1.theorem1_of`, ten files. No code
is ported from another project. The code was written by AI agents of Steve Hubbard's Lean Lab
(Claude by Anthropic) and packaged by Claude.

* `Common/Goldbach.lean`, `Tao2012/Statements.lean` and `Tao2012/SmallRange.lean` are copied from
  `entries/tchudakov1938`; `SchnirelmannConstant/Defs.lean`, `Ramare1995/Section9.lean` and
  `Ramare1995/Theorem91.lean` from `entries/mann1942`.
* `Ramare1995/Statements.lean`, `HypB.lean`, `Greedy.lean` and `Theorem1.lean` are converted from
  the lab to the Lean module system for v4.35.0-rc3. From `Statements.lean` the declarations
  `large_even`, `small_even`, `theorem1` and `corollary`, which rest on steps stated there
  without proof, are removed.

`HypB.lean` checks its Lucas certificates with `decide +kernel`.
