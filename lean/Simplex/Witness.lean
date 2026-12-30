-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Simplex.Defs
public import Simplex.IrrationalHeight
public import Simplex.ThinProj

@[expose] public section
noncomputable section
open Filter Set Topology MeasureTheory Finset BigOperators
namespace SimplexParity

/-! Concrete compiled non-vacuous witnesses confirming that our definitions are
nontrivial and match the intended mathematical objects. -/

/-- Witness 1: For `k = 2`, `simplexSet 2 1` is empty (radius `1 - 2 < 0`), so `simplexParity 2 1`
is identically `0` even on the all-ones field. -/
theorem witness_simplexSet_empty_below_k :
    simplexParity 2 1 (fun _ => (1 : Bit)) = 0 := by
  have hempty : simplexSet 2 1 = ∅ := by
    ext i
    simp [simplexSet]
  simp [simplexParity, hempty]

/-- Witness 2: For `k = 2`, `simplexSet 2 2` is the singleton `{0}`, so `simplexParity 2 2`
of the all-ones field is `1 ≠ 0` (non-vacuous). -/
theorem witness_simplexParity_allOnes_two :
    simplexParity 2 2 (fun _ => (1 : Bit)) = 1 := by
  have hsing : simplexSet 2 2 = {fun _ => 0} := by
    ext i
    simp only [simplexSet, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
      Finset.mem_singleton]
    constructor
    · intro ⟨_, hle⟩
      have h0 : ∑ a : Fin 2, i a = 0 := by omega
      have h1 : i 0 + i 1 = 0 := by simpa [Fin.sum_univ_two] using h0
      ext j
      fin_cases j
      · change i 0 = 0; omega
      · change i 1 = 0; omega
    · rintro rfl
      refine ⟨fun _ => by simp, ?_⟩
      simp
  simp [simplexParity, hsing]

/-- Witness 3: The Dirac mass at the all-ones field is an ergodic stationary law on `BinField 2`
with `ZeroLatticeEntropy 2`. -/
theorem witness_dirac_ergodic_zeroEntropy :
    let ν : Measure (BinField 2) := Measure.dirac (fun _ => (1 : Bit))
    IsErgodicShift 2 ν ∧ ZeroLatticeEntropy 2 ν := by
  intro ν
  have hstat : IsStationary 2 ν := by
    refine ⟨inferInstance, fun g => ?_⟩
    have hmeas : Measurable (shift g : BinField 2 → BinField 2) :=
      Measurable.of_eval (fun i => measurable_pi_apply (i + g))
    refine ⟨hmeas, ?_⟩
    change Measure.map (shift g) (Measure.dirac (fun _ => (1 : Bit))) =
      Measure.dirac (fun _ => (1 : Bit))
    rw [Measure.map_dirac' hmeas]
    rfl
  refine ⟨⟨hstat, fun E hE _ => ?_⟩, ?_⟩
  · by_cases hmem : (fun _ : Lat 2 => (1 : Bit)) ∈ E
    · right; simp [ν, Measure.dirac_apply' _ hE, hmem]
    · left; simp [ν, Measure.dirac_apply' _ hE, hmem]
  · have hzero : ∀ L : ℕ, shannonEntropy ν (restrictField (latticeCube 2 L)) = 0 := by
      intro L
      simp only [shannonEntropy]
      apply Finset.sum_eq_zero
      intro a _
      have hmeas : MeasurableSet (restrictField (latticeCube 2 L) ⁻¹' {a}) := by
        have hm : Measurable (restrictField (latticeCube 2 L)) :=
          Measurable.of_eval (fun g => measurable_pi_apply g.1)
        exact hm (measurableSet_singleton a)
      by_cases ha : restrictField (latticeCube 2 L) (fun _ => (1 : Bit)) = a
      · have h1 : ν (restrictField (latticeCube 2 L) ⁻¹' {a}) = 1 := by
          simp [ν, Measure.dirac_apply' _ hmeas, ha]
        simp [h1]
      · have h0 : ν (restrictField (latticeCube 2 L) ⁻¹' {a}) = 0 := by
          simp [ν, Measure.dirac_apply' _ hmeas, ha]
        simp [h0]
    simp [ZeroLatticeEntropy, hzero]

/-- Witness 4: The identity matrix `1 : Matrix (Fin 2) (Fin 2) ℝ` satisfies `SeparatesVertices`. -/
theorem witness_separatesVertices_id :
    SeparatesVertices (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  intro u v huv
  have h0 : vertexVec u 0 = vertexVec v 0 := by
    simpa [Fin.sum_univ_two, Matrix.one_apply] using congr_fun huv 0
  have h1 : vertexVec u 1 = vertexVec v 1 := by
    simpa [Fin.sum_univ_two, Matrix.one_apply] using congr_fun huv 1
  clear huv
  revert u v h0 h1
  decide

/-- Witness 5: The coordinate axes union `{g : Lat 2 | g 0 = 0 ∨ g 1 = 0}` satisfies `ThinProj 2 1`. -/
theorem witness_thinProj_axes :
    ThinProj 2 1 {g : Lat 2 | g 0 = 0 ∨ g 1 = 0} := by
  intro F hFS
  have hsplit : F ⊆ (F.filter fun g => g 0 = 0) ∪ (F.filter fun g => g 1 = 0) := by
    intro g hg
    have := hFS hg
    simp only [Finset.mem_union, Finset.mem_filter]
    rcases this with h0 | h1
    · left; exact ⟨hg, h0⟩
    · right; exact ⟨hg, h1⟩
  have hle : F.card ≤ (F.filter fun g => g 0 = 0).card + (F.filter fun g => g 1 = 0).card :=
    (Finset.card_le_card hsplit).trans (Finset.card_union_le _ _)
  have h0 : (F.filter fun g => g 0 = 0).card ≤ (F.image (dropCoord (0 : Fin 2))).card := by
    have hinj : Set.InjOn (dropCoord (0 : Fin 2)) (F.filter fun g => g 0 = 0 : Set (Lat 2)) := by
      intro x hx y hy hxy
      simp only [Finset.mem_coe, Finset.mem_filter] at hx hy
      ext j
      fin_cases j
      · exact hx.2.trans hy.2.symm
      · simpa [dropCoord] using congr_fun hxy 1
    rw [← Finset.card_image_of_injOn hinj]
    exact Finset.card_le_card (Finset.image_subset_image (Finset.filter_subset _ _))
  have h1 : (F.filter fun g => g 1 = 0).card ≤ (F.image (dropCoord (1 : Fin 2))).card := by
    have hinj : Set.InjOn (dropCoord (1 : Fin 2)) (F.filter fun g => g 1 = 0 : Set (Lat 2)) := by
      intro x hx y hy hxy
      simp only [Finset.mem_coe, Finset.mem_filter] at hx hy
      ext j
      fin_cases j
      · simpa [dropCoord] using congr_fun hxy 0
      · exact hx.2.trans hy.2.symm
    rw [← Finset.card_image_of_injOn hinj]
    exact Finset.card_le_card (Finset.image_subset_image (Finset.filter_subset _ _))
  simpa [Fin.sum_univ_two] using hle.trans (Nat.add_le_add h0 h1)

end SimplexParity
end
