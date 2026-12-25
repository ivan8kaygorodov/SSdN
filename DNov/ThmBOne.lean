import DNov.SNov

/-!
# Theorem B for `δ = 1`: every class ideal `𝔅 = 𝔄_λ` has the unique maximal graded ideal `ker λ`
(right nilpotent, quotient `≅ ℂ`), by `lem:snov` ([lpx19] = hypothesis `LPX`)
-/

set_option linter.unusedSectionVars false

universe u

namespace DNov

open Module Module.End

variable {K : Type u} {V : Type u} [Field K] [AddCommGroup V] [Module K V] [IsAlgClosed K]
  [FiniteDimensional K V] [CharZero K] {μ : Mult K V} {G : Grading μ}

lemma isRep_one (h : IsDNovSuper (1 : K) G) (l : Module.Dual K (G.part 0)) : IsRep h l := by
  rintro κ - ⟨k, rfl⟩
  exact ⟨0, by simp⟩

/-- **Theorem B** (A) for `δ = 1` and one class: the superalgebra `𝔅 = 𝔄_λ` has the unique maximal
graded ideal `ker λ|_𝔅`, which is right nilpotent, with quotient `≅ ℂ` -/
theorem thm_B_class_one (hlpx : LPX K) (h : IsDNovSuper (1 : K) G) {l : Module.Dual K (G.part 0)}
    (hl : prsD μ (G.part 0) l ≠ ⊥) (hl0 : l ≠ 0) :
    let hB1 := hB (h := h) one_ne_zero (isRep_one h l)
    IsGradedIdeal (GB one_ne_zero (isRep_one h l)) (LinearMap.ker (lext _ (lB one_ne_zero (isRep_one h l)))) ∧
    (∀ J, IsGradedIdeal (GB one_ne_zero (isRep_one h l)) J → J ≠ ⊤ →
      J ≤ LinearMap.ker (lext _ (lB one_ne_zero (isRep_one h l)))) ∧
    ∃ hI : IsGradedIdeal (GB one_ne_zero (isRep_one h l))
        (LinearMap.ker (lext _ (lB one_ne_zero (isRep_one h l)))),
      IsRightNil (subMult _ _ (rootNull_closed hI)) ∧ Isom (quotMult _ _ hI.1) (mulK K) := by
  intro hB1
  have hroot : ∀ κ' ∈ sroots hB1, κ' = lB one_ne_zero (isRep_one h l) := by
    intro κ' hκ'
    obtain ⟨k, hk⟩ := lB_hΛ one_ne_zero (isRep_one h l) hl hl0 κ' hκ'
    simpa using hk
  exact lem_snov hB1 _ hroot (lB_ne one_ne_zero (isRep_one h l) hl hl0)
    ((mem_sroots hB1).2 (lB_prs one_ne_zero (isRep_one h l) hl)) hlpx

end DNov
