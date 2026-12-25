import DNov.ThmBFull
import DNov.ThmBOne

/-!
# §3–§4 for `δ = 1`: the class ideals, and Theorem D (A) for Novikov superalgebras
-/

set_option linter.unusedSectionVars false

universe u

namespace DNov

open Module

variable {K : Type u} {V : Type u} [Field K] [AddCommGroup V] [Module K V] [IsAlgClosed K]
  [FiniteDimensional K V] [CharZero K] {μ : Mult K V} {G : Grading μ} {δ : K}

/-- a graded ideal of a class ideal on which `λ` vanishes is a root-null graded ideal of `𝔄` -/
theorem mapB_rootNull {h : IsDNovSuper δ G} {l : Module.Dual K (G.part 0)} (hδ0 : δ ≠ 0)
    (hrep : IsRep h l) {M : Submodule K (Bc (μ := μ) (δ := δ) l)}
    (hM : IsGradedIdeal (GB hδ0 hrep) M) (hlM : ∀ x ∈ M, lext (GB hδ0 hrep) (lB hδ0 hrep) x = 0) :
    RootNull h (M.map (Bc (μ := μ) (δ := δ) l).subtype) := by
  have hC1 := clsC_hC1 (h := h) (l := l) hδ0
  have hC2 := clsC_hC2 (h := h) hδ0 hrep
  have hsup := clsB_sup h (clsC (δ := δ) l)
  have hideal : IsIdeal μ (M.map (Bc (μ := μ) (δ := δ) l).subtype) := by
    rintro y _ ⟨x', hx', rfl⟩
    obtain ⟨yb, hyb, yc, hyc, rfl⟩ := Submodule.mem_sup.1
      (hsup ▸ Submodule.mem_top : y ∈ clsB (μ := μ) (clsC (δ := δ) l) ⊔ clsB (μ := μ) (clsC (δ := δ) l)ᶜ)
    have hz := clsB_mul_zero h _ hC1 hC2 x'.2 hyc
    have h1 := hM.1 ⟨yb, hyb⟩ x' hx'
    simp only [Submodule.subtype_apply, map_add, LinearMap.add_apply, hz.1, hz.2, add_zero]
    exact ⟨⟨_, h1.1, rfl⟩, ⟨_, h1.2, rfl⟩⟩
  refine ⟨⟨hideal, ?_⟩, fun κ hκ x hx h0 => ?_⟩
  · refine le_antisymm (fun x hx => ?_) (sup_le inf_le_left inf_le_left)
    obtain ⟨x', hx', rfl⟩ := hx
    have hx'' : x' ∈ M ⊓ (GB hδ0 hrep).part 0 ⊔ M ⊓ (GB hδ0 hrep).part 1 := hM.2 ▸ hx'
    obtain ⟨a, ⟨haI, ha⟩, b, ⟨hbI, hb⟩, rfl⟩ := Submodule.mem_sup.1 hx''
    simp only [map_add, Submodule.subtype_apply, Submodule.coe_add]
    exact Submodule.add_mem_sup ⟨⟨a, haI, rfl⟩, ha⟩ ⟨⟨b, hbI, rfl⟩, hb⟩
  · obtain ⟨x', hx', rfl⟩ := hx
    simp only [Submodule.subtype_apply] at h0 ⊢
    obtain ⟨w, hw, hw0, -, hwe⟩ := lem_snil_eigvec h κ ((mem_sroots h).1 hκ)
    by_cases hκC : κ ∈ clsC (δ := δ) l
    · obtain ⟨n, rfl⟩ := hκC
      have hlx := hlM x' hx'
      have e1 : lext (GB hδ0 hrep) (lB hδ0 hrep) x' = l ⟨(x' : V), h0⟩ := by
        rw [show lext (GB hδ0 hrep) (lB hδ0 hrep) x' = lB hδ0 hrep ⟨x', h0⟩ from lext_even _ ⟨x', h0⟩]
        rfl
      simp only [LinearMap.smul_apply, smul_eq_mul]
      rw [← e1, hlx, mul_zero]
    · have hwc : w ∈ clsB (μ := μ) (clsC (δ := δ) l)ᶜ :=
        le_biSup (prsD μ (G.part 0)) (show κ ∈ (clsC (δ := δ) l)ᶜ from hκC) hw
      have hz := (clsB_mul_zero h _ hC1 hC2 x'.2 hwc).2
      rw [hwe] at hz
      have := (smul_eq_zero.1 hz).resolve_right hw0
      rwa [show lext G κ (x' : V) = κ ⟨x', h0⟩ from lext_even κ ⟨x', h0⟩] at this

/-- **Theorem D** (A) for `δ = 1` (Novikov superalgebras; [lpx19] = `LPX`): a semisimple
superalgebra has `𝔄₁ = 0`, `𝔄₀ = 0`, and is the direct sum of the root subspaces `𝔄_λ`, each `≅ ℂ` -/
theorem thm_D_A_one (hlpx : LPX K) (h : IsDNovSuper (1 : K) G) (hss : IsSemisimpleS G) :
    G.part 1 = ⊥ ∧ prsD μ (G.part 0) 0 = ⊥ ∧
    (iSup (fun l : repSys h one_ne_zero => Bc (μ := μ) (δ := (1 : K)) l.1) = ⊤) ∧
    iSupIndep (fun l : repSys h one_ne_zero => Bc (μ := μ) (δ := (1 : K)) l.1) ∧
    ∀ l : repSys h one_ne_zero,
      Isom (subMult μ _ (Bc_closed (h := h) one_ne_zero (isRep_one h l.1))) (mulK K) := by
  have hR := Rad_eq_bot_of_ss h hss
  have hA0 : prsD μ (G.part 0) 0 = ⊥ := eq_bot_iff.2 (hR ▸ le_Rad h (A0_rootNull h one_ne_zero))
  -- the maximal graded ideals of the class ideals vanish
  have hM : ∀ l : Module.Dual K (G.part 0), prsD μ (G.part 0) l ≠ ⊥ → l ≠ 0 →
      LinearMap.ker (lext (GB one_ne_zero (isRep_one h l)) (lB one_ne_zero (isRep_one h l))) = ⊥ := by
    intro l hl hl0
    obtain ⟨hg, -, -⟩ := thm_B_class_one hlpx h hl hl0
    have hrn := mapB_rootNull (h := h) one_ne_zero (isRep_one h l) hg (fun x hx => hx)
    rw [eq_bot_iff]
    intro x hx
    have : (x : V) ∈ Rad h := le_Rad h hrn ⟨x, hx, rfl⟩
    rw [hR, Submodule.mem_bot] at this
    exact (Submodule.mem_bot _).2 (Subtype.ext this)
  have hodd : G.part 1 = ⊥ := by
    rw [eq_bot_iff, ← hR]
    intro x hx
    rw [sum_piS h x]
    refine Submodule.sum_mem _ fun κ hκ => ?_
    by_cases hκ0 : κ = 0
    · subst hκ0; exact le_Rad h (A0_rootNull h one_ne_zero) (piS_mem h 0 x)
    · obtain ⟨hRs, hc⟩ := mem_cls_repOf h one_ne_zero hκ hκ0
      have hspec := repSys_spec h one_ne_zero hRs
      set lR := repOf h one_ne_zero κ
      have hB : piS h κ x ∈ Bc (μ := μ) (δ := (1 : K)) lR := le_biSup (prsD μ (G.part 0)) hc (piS_mem h κ x)
      have hrn := mapB_rootNull (h := h) one_ne_zero (isRep_one h lR)
        (thm_B_class_one hlpx h ((mem_sroots h).1 hspec.1) hspec.2.2.1).1 (fun y hy => hy)
      refine le_Rad h hrn ⟨⟨_, hB⟩, ?_, rfl⟩
      exact lext_odd _ (show (⟨piS h κ x, hB⟩ : Bc (μ := μ) (δ := (1 : K)) lR) ∈ (GB one_ne_zero (isRep_one h lR)).part 1
        from piS_part h κ hx)
  obtain ⟨hsup, hind⟩ := thm_B_decomp h one_ne_zero
  refine ⟨hodd, hA0, ?_, hind.comp (fun a b e => Option.some_injective _ e), fun l => ?_⟩
  · rw [eq_top_iff, ← hsup]
    refine iSup_le fun o => ?_
    cases o with
    | none => simp [hA0]
    | some l => exact le_iSup_of_le l le_rfl
  · have hspec := repSys_spec h one_ne_zero l.2
    obtain ⟨-, -, hI, -, hiso⟩ := thm_B_class_one hlpx h ((mem_sroots h).1 hspec.1) hspec.2.2.1
    exact (isom_quot_bot hI.1 (hM l.1 ((mem_sroots h).1 hspec.1) hspec.2.2.1)).trans' hiso

end DNov
