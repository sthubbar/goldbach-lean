# Using goldbach-lean from your own project

Three consumer projects, each requiring one entry by git, at commit
`359208f9f35697b6569cebd725b2141319261c36`. The theorems they use are proved without hypotheses. The binary
Goldbach conjecture is open and nothing here proves it.

## One entry to a project

The entries share module names under `LeanLab`, and some of the shared files differ between
entries, so do not require two entries in one project.

`renyi1948` holds every `LeanLab` file of `bombierivinogradov1965` except one,
`LeanLab/PNTPort/BVMax/PiPi.lean`, and the shared files are identical. Requiring `renyi1948`
alone therefore gives Renyi's theorem and Bombieri-Vinogradov for `psi`, but not `bvPiPi`. For
`bvPiPi` require `bombierivinogradov1965`.

## Steps

Make a new folder with three files: `lean-toolchain` containing the line
`leanprover/lean4:v4.35.0-rc3`, then `lakefile.toml` and `Consumer.lean` as given below. Append
the `#print axioms` lines listed for that project to `Consumer.lean`. Run, one at a time:

```sh
lake update
lake exe cache get
lake build
```

Each theorem should report `[propext, Classical.choice, Quot.sound]`.

The build times are for the last command on a 2 core machine with 7 GB of memory, after the
Mathlib cache was fetched; the entry's own files are compiled from source. Allow about 8 GB of
disk for each project.

## renyi1948

`lakefile.toml`:

```toml
name = "consumer_renyi1948"
defaultTargets = ["Consumer"]

[[require]]
name = "GoldbachLeanRenyi1948"
git = "https://github.com/sthubbar/goldbach-lean"
rev = "359208f9f35697b6569cebd725b2141319261c36"
subDir = "entries/renyi1948"

[[lean_lib]]
name = "Consumer"
```

`Consumer.lean`:

```lean
module

public import SolutionRenyi1948

/-!
Uses Rényi's theorem with 8 prime factors and the Bombieri-Vinogradov theorem, both from the
`renyi1948` entry of goldbach-lean.
-/

/-- Every large even number is a prime plus a number with at most 8 prime factors. -/
theorem consumer_renyi :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      ∃ p m : ℕ, p.Prime ∧ 0 < m ∧ N = p + m ∧ ArithmeticFunction.cardFactors m ≤ 8 :=
  LeanLab.PNTPort.BVMax.renyi8_fixedK

/-- Bombieri-Vinogradov, from the same import. -/
theorem consumer_renyi_bv : LeanLab.PNTPort.BVMax.BombieriVinogradovMax :=
  LeanLab.PNTPort.BVMax.bombieriVinogradovMax
```

Lines to append:

```lean
#print axioms consumer_renyi
#print axioms consumer_renyi_bv
```

Result: built, exit 0, `lake build` 2313 s, about 39 minutes, on 2026-12-24. Both listed theorems report the three standard axioms. This is also the test that `renyi1948` alone gives both Renyi and Bombieri-Vinogradov.

## bombierivinogradov1965

`lakefile.toml`:

```toml
name = "consumer_bombierivinogradov1965"
defaultTargets = ["Consumer"]

[[require]]
name = "GoldbachLeanBombieriVinogradov1965"
git = "https://github.com/sthubbar/goldbach-lean"
rev = "359208f9f35697b6569cebd725b2141319261c36"
subDir = "entries/bombierivinogradov1965"

[[lean_lib]]
name = "Consumer"
```

`Consumer.lean`:

```lean
module

public import SolutionBombieriVinogradov1965

/-!
Uses the Bombieri-Vinogradov theorem from the `bombierivinogradov1965` entry of goldbach-lean.
-/

/-- Bombieri-Vinogradov with the maximum over `y ≤ x` and over reduced residues. -/
theorem consumer_bv : LeanLab.PNTPort.BVMax.BombieriVinogradovMax :=
  LeanLab.PNTPort.BVMax.bombieriVinogradovMax

/-- The form for `π(y; q, a) - π(y) / φ(q)`. -/
theorem consumer_bv_pi : LeanLab.PNTPort.BVMax.BVPiPi :=
  LeanLab.PNTPort.BVMax.bvPiPi
```

Lines to append:

```lean
#print axioms consumer_bv
#print axioms consumer_bv_pi
```

Result: built, exit 0, `lake build` 890 s, about 15 minutes, on 2026-12-24. Both listed theorems report the three standard axioms. 

## heathbrown1985

`lakefile.toml`:

```toml
name = "consumer_heathbrown1985"
defaultTargets = ["Consumer"]

[[require]]
name = "GoldbachLeanHeathBrown1985"
git = "https://github.com/sthubbar/goldbach-lean"
rev = "359208f9f35697b6569cebd725b2141319261c36"
subDir = "entries/heathbrown1985"

[[lean_lib]]
name = "Consumer"
```

`Consumer.lean`:

```lean
module

public import SolutionHeathBrown1985

/-!
Uses Vinogradov's three primes theorem from the `heathbrown1985` entry of goldbach-lean.
-/

/-- Every sufficiently large odd number is a sum of three primes. -/
theorem consumer_vinogradov : ∃ C : ℝ, LeanLab.Ternary.TernaryAbove C :=
  LeanLab.PNTPort.PsiChi.vinogradov_three_primes
```

Lines to append:

```lean
#print axioms consumer_vinogradov
```

Result: built, exit 0, `lake build` 733 s, about 12 minutes, on 2026-12-24. The theorem reports the three standard axioms. These three files were also extracted from this README into a clean folder and built from there.
