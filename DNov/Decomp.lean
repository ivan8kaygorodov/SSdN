import DNov.Roots
import Mathlib.Algebra.DirectSum.Module

/-!
# Projections of an internal direct sum of subspaces

For an independent family `p : ι → Submodule K V` with `⨆ p = ⊤`, `proj p i` is the projection onto
`p i` along the others (the `π_κ` of §1.3), with:
`proj_of_mem`, `proj_mem`, `sum_proj`, `mem_iSup_of_proj`, `proj_comm` (commutes with every
operator preserving all `p i`).
-/

set_option linter.unusedSectionVars false

namespace DNov

open Module

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V] [DecidableEq ι]
  {p : ι → Submodule K V}

/-- the decomposition isomorphism `⨁ p i ≃ V` -/
noncomputable def decompEquiv (hi : iSupIndep p) (hs : iSup p = ⊤) :
    (DirectSum ι fun i => p i) ≃ₗ[K] V :=
  LinearEquiv.ofBijective (DirectSum.coeLinearMap p)
    (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hi hs)

/-- the projection `π_i` -/
noncomputable def proj (hi : iSupIndep p) (hs : iSup p = ⊤) (i : ι) : V →ₗ[K] V :=
  (p i).subtype ∘ₗ DirectSum.component K ι (fun i => p i) i ∘ₗ (decompEquiv hi hs).symm.toLinearMap

variable (hi : iSupIndep p) (hs : iSup p = ⊤)

lemma proj_apply (i : ι) (v : V) : proj hi hs i v = ((decompEquiv hi hs).symm v i : V) := rfl

lemma proj_mem (i : ι) (v : V) : proj hi hs i v ∈ p i := (((decompEquiv hi hs).symm v) i).2

lemma symm_of_mem {j : ι} {v : V} (hv : v ∈ p j) :
    (decompEquiv hi hs).symm v = DirectSum.of (fun i => p i) j ⟨v, hv⟩ := by
  apply (decompEquiv hi hs).injective
  rw [LinearEquiv.apply_symm_apply]
  exact (DirectSum.coeLinearMap_of p j ⟨v, hv⟩).symm

lemma proj_of_mem {i j : ι} {v : V} (hv : v ∈ p j) :
    proj hi hs i v = if i = j then v else 0 := by
  rw [proj_apply, symm_of_mem hi hs hv]
  split_ifs with h
  · subst h; simp
  · have h0 : (DirectSum.of (fun i => p i) j ⟨v, hv⟩) i = 0 := DirectSum.of_eq_of_ne _ _ _ h
    rw [h0]; rfl

lemma proj_self {i : ι} {v : V} (hv : v ∈ p i) : proj hi hs i v = v := by
  simp [proj_of_mem hi hs hv]

lemma proj_ne {i j : ι} (h : i ≠ j) {v : V} (hv : v ∈ p j) : proj hi hs i v = 0 := by
  simp [proj_of_mem hi hs hv, h]

lemma sum_proj [DecidableEq V] (v : V) :
    v = ∑ i ∈ ((decompEquiv hi hs).symm v).support, proj hi hs i v := by
  conv_lhs => rw [← (decompEquiv hi hs).apply_symm_apply v]
  change DirectSum.coeLinearMap p _ = _
  rw [DirectSum.coeLinearMap_eq_dfinsuppSum, DFinsupp.sum]
  rfl

lemma mem_iSup_of_proj (S : Set ι) {v : V} (h : ∀ i, i ∉ S → proj hi hs i v = 0) :
    v ∈ ⨆ i ∈ S, p i := by
  classical
  rw [sum_proj hi hs v]
  refine Submodule.sum_mem _ fun i _ => ?_
  by_cases hiS : i ∈ S
  · exact Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem hiS (proj_mem hi hs i v))
  · rw [h i hiS]; exact Submodule.zero_mem _

lemma mem_of_proj {j : ι} {v : V} (h : ∀ i, i ≠ j → proj hi hs i v = 0) : v ∈ p j := by
  have := mem_iSup_of_proj hi hs {j} (fun i hi' => h i hi')
  simpa using this

/-- `π_i` commutes with every operator preserving all `p i` -/
lemma proj_comm (f : V →ₗ[K] V) (hf : ∀ i v, v ∈ p i → f v ∈ p i) (i : ι) (v : V) :
    proj hi hs i (f v) = f (proj hi hs i v) := by
  classical
  conv_lhs => rw [sum_proj hi hs v]
  rw [map_sum, map_sum]
  rw [Finset.sum_eq_single i]
  · rw [proj_self hi hs (hf i _ (proj_mem hi hs i v))]
  · intro j _ hji
    exact proj_ne hi hs (Ne.symm hji) (hf j _ (proj_mem hi hs j v))
  · intro hnot
    rw [DFinsupp.notMem_support_iff] at hnot
    have : proj hi hs i v = 0 := by rw [proj_apply, hnot]; rfl
    rw [this, map_zero, map_zero]
end DNov
