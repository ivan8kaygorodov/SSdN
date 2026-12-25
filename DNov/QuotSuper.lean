import DNov.ThmB

/-!
# Quotient superalgebras `𝔄/𝓘` by graded ideals
-/

set_option linter.unusedSectionVars false

namespace DNov

open Module Module.End

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] {μ : Mult K V} {G : Grading μ}

/-- the induced grading on `𝔄/𝓘` -/
def quotGrading (G : Grading μ) (I : Submodule K V) (hI : IsGradedIdeal G I) :
    Grading (quotMult μ I hI.1) where
  part i := (G.part i).map I.mkQ
  compl := by
    constructor
    · rw [disjoint_iff, eq_bot_iff]
      rintro v ⟨⟨a, ha, rfl⟩, ⟨b, hb, hab⟩⟩
      rw [Submodule.mem_bot]
      have hd : b - a ∈ I := by
        rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, sub_eq_zero]; exact hab
      obtain ⟨h1, -⟩ := comp_mem hI.2 hd (Submodule.neg_mem _ ha) hb (by abel)
      have : a ∈ I := by simpa using h1
      exact (Submodule.Quotient.mk_eq_zero _).2 this
    · rw [codisjoint_iff, eq_top_iff]
      intro v _
      induction v using Submodule.Quotient.induction_on with | H v =>
      obtain ⟨v0, h0, v1, h1, rfl⟩ := G.exists_decomp v
      rw [Submodule.Quotient.mk_add]
      exact Submodule.add_mem_sup ⟨v0, h0, rfl⟩ ⟨v1, h1, rfl⟩
  mul_mem i j x y hx hy := by
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    exact ⟨μ a b, G.mul_mem i j _ _ ha hb, by simp⟩

lemma quotGrading_mem {I : Submodule K V} (hI : IsGradedIdeal G I) {i : ZMod 2} {v : V ⧸ I}
    (hv : v ∈ (quotGrading G I hI).part i) : ∃ a ∈ G.part i, Submodule.Quotient.mk a = v := by
  obtain ⟨a, ha, rfl⟩ := hv; exact ⟨a, ha, rfl⟩

lemma isDNovSuper_quot {δ : K} (h : IsDNovSuper δ G) {I : Submodule K V} (hI : IsGradedIdeal G I) :
    IsDNovSuper δ (quotGrading G I hI) := by
  constructor
  · intro i j k x y z hx hy hz
    obtain ⟨a, ha, rfl⟩ := quotGrading_mem hI hx
    obtain ⟨b, hb, rfl⟩ := quotGrading_mem hI hy
    obtain ⟨c, hc, rfl⟩ := quotGrading_mem hI hz
    simp only [quotMult_mk, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_sub]
    rw [h.1 i j k a b c ha hb hc]
  · intro i j k x y z hx hy hz
    obtain ⟨a, ha, rfl⟩ := quotGrading_mem hI hx
    obtain ⟨b, hb, rfl⟩ := quotGrading_mem hI hy
    obtain ⟨c, hc, rfl⟩ := quotGrading_mem hI hz
    simp only [quotMult_mk, ← Submodule.Quotient.mk_smul]
    rw [h.2 i j k a b c ha hb hc]

/-- the quotient by a maximal graded ideal with nonzero square is a simple superalgebra -/
lemma simpleSuper_quot {I : Submodule K V} (hI : IsGradedIdeal G I)
    (hmax : ∀ J, IsGradedIdeal G J → I ≤ J → J = I ∨ J = ⊤) (hsq : quotMult μ I hI.1 ≠ 0) :
    IsSimpleSuper (quotGrading G I hI) := by
  refine ⟨hsq, fun J hJ => ?_⟩
  obtain ⟨hJ', hIJ⟩ := ideal_comap_quot I hI.1 hJ.1
  have hgr : J.comap I.mkQ = J.comap I.mkQ ⊓ G.part 0 ⊔ J.comap I.mkQ ⊓ G.part 1 := by
    refine le_antisymm (fun x hx => ?_) (sup_le inf_le_left inf_le_left)
    obtain ⟨x0, h0, x1, h1, rfl⟩ := G.exists_decomp x
    have hx' : (Submodule.Quotient.mk (x0 + x1) : V ⧸ I) ∈
        J ⊓ (quotGrading G I hI).part 0 ⊔ J ⊓ (quotGrading G I hI).part 1 := hJ.2 ▸ hx
    obtain ⟨u, ⟨huJ, hu⟩, w, ⟨hwJ, hw⟩, huw⟩ := Submodule.mem_sup.1 hx'
    obtain ⟨a, ha, rfl⟩ := quotGrading_mem hI hu
    obtain ⟨b, hb, rfl⟩ := quotGrading_mem hI hw
    -- `x0 - a ∈ I` and `x1 - b ∈ I`
    have hd : (x0 - a) + (x1 - b) ∈ I := by
      rw [← Submodule.Quotient.mk_eq_zero, show (x0 - a) + (x1 - b) = (x0 + x1) - (a + b) by abel,
        Submodule.Quotient.mk_sub, Submodule.Quotient.mk_add (p := I) (x := a) (y := b), huw, sub_self]
    obtain ⟨hd0, hd1⟩ := comp_mem hI.2 hd (Submodule.sub_mem _ h0 ha) (Submodule.sub_mem _ h1 hb) rfl
    have hx0 : x0 ∈ J.comap I.mkQ := by
      have : x0 = (x0 - a) + a := by abel
      rw [this]; exact Submodule.add_mem _ (hIJ hd0) huJ
    have hx1 : x1 ∈ J.comap I.mkQ := by
      have : x1 = (x1 - b) + b := by abel
      rw [this]; exact Submodule.add_mem _ (hIJ hd1) hwJ
    exact Submodule.add_mem_sup ⟨hx0, h0⟩ ⟨hx1, h1⟩
  rcases hmax _ ⟨hJ', hgr⟩ hIJ with he | he
  · left
    refine eq_bot_iff.2 fun v hv => ?_
    induction v using Submodule.Quotient.induction_on with | H v =>
    rw [Submodule.mem_bot, Submodule.Quotient.mk_eq_zero]
    have : v ∈ J.comap I.mkQ := hv
    rwa [he] at this
  · right
    refine eq_top_iff.2 fun v _ => ?_
    induction v using Submodule.Quotient.induction_on with | H v =>
    have : v ∈ J.comap I.mkQ := he ▸ Submodule.mem_top
    exact this

end DNov
