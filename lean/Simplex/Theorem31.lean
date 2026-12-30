-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Simplex.HaarExtension
public import Simplex.CarryEncode
public import Simplex.SignApprox

@[expose] public section
noncomputable section
open Filter Set Topology MeasureTheory
namespace SimplexParity

/-- Theorem 3.1 (`sim:thm:simplex`), stationary equivalence (proved from Lean's three standard
axioms alone, with zero external hypotheses):
for every `k ≥ 1`, the linear commuting pointwise ergodic assertion `P_k` is equivalent to
almost sure convergence of `(1/N) ∑_{n=1}^N (-1)^{L_n(w)}` under every stationary law on
`BinField k`. -/
theorem theorem_3_1_stationary {k : ℕ} (hk : 1 ≤ k) :
    Pk k ↔ ∀ ν : Measure (BinField k), IsStationary k ν → ConvergesAE ν (simplexAvg k) := by
  constructor
  · exact stationary_simplex_of_pk hk
  · intro hstat
    exact pk_of_binary_signs k (binary_signs_of_stationary_simplex hk hstat)

/-- Theorem 3.1 (`sim:thm:simplex`), full statement including ergodic reduction:
given `ℤ^k` ergodic decomposition on `BinField k`, `P_k` is equivalent to almost sure convergence
of `(1/N) ∑_{n=1}^N (-1)^{L_n(w)}` under every stationary law, and equivalently under every
ergodic stationary law. -/
theorem theorem_3_1 {k : ℕ} (hk : 1 ≤ k) (hdec : ErgodicDecomposition k) :
    (Pk k ↔ ∀ ν : Measure (BinField k), IsStationary k ν → ConvergesAE ν (simplexAvg k)) ∧
    (Pk k ↔ ∀ ν : Measure (BinField k), IsErgodicShift k ν → ConvergesAE ν (simplexAvg k)) := by
  have hst := theorem_3_1_stationary hk
  refine ⟨hst, hst.trans ⟨fun h ν hν => h ν hν.1, fun herg ν hν => ?_⟩⟩
  have hmeas := measurableSet_simplexAvg_converges k
  have hzero : ν {w : BinField k | ∃ L : ℝ, Tendsto (fun N => simplexAvg k N w) atTop (𝓝 L)}ᶜ = 0 :=
    hdec _ hmeas (fun μ hμ => by
      have hconv := herg μ hμ
      rwa [ConvergesAE, ae_iff] at hconv) ν hν
  rwa [ConvergesAE, ae_iff]

end SimplexParity
end
