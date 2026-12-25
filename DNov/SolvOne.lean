import DNov.Solv

/-!
# `rem:solv` for `δ = 1` (Novikov superalgebras, with the cited [lpx19] = `LPX`)
-/

set_option linter.unusedSectionVars false

universe u

namespace DNov

open Module

variable {K : Type u} {V : Type u} [Field K] [AddCommGroup V] [Module K V] [IsAlgClosed K]
  [FiniteDimensional K V] [CharZero K] {μ : Mult K V} {G : Grading μ}

/-- **Remark `rem:solv`** (`δ = 1`): every solvable graded ideal lies in `Rad(𝔄)` -/
theorem solvable_le_Rad_one (hlpx : LPX K) (h : IsDNovSuper (1 : K) G) {J : Submodule K V}
    (hJ : IsGradedIdeal G J) (hs : IsSolvableI μ J) : J ≤ Rad h := by
  classical
  intro x hx
  rw [sum_piS h x]
  refine Submodule.sum_mem _ fun κ hκ => ?_
  by_cases hκ0 : κ = 0
  · subst hκ0; exact le_Rad h (A0_rootNull h one_ne_zero) (piS_mem h 0 x)
  have hrep := isRep_one h κ
  have hl := (mem_sroots h).1 hκ
  set C := clsC (δ := (1 : K)) κ
  have hC1 := clsC_hC1 (h := h) (l := κ) one_ne_zero
  have hC2 := clsC_hC2 (h := h) one_ne_zero hrep
  set B := Bc (μ := μ) (δ := (1 : K)) κ
  set J1 := J.map (pC h C)
  have hJ1 : IsGradedIdeal G J1 := by
    refine ⟨?_, ?_⟩
    · rintro y _ ⟨u, hu, rfl⟩
      exact ⟨by rw [pC_mulL one_ne_zero hrep]; exact ⟨_, (hJ.1 y u hu).1, rfl⟩,
        by rw [pC_mulR one_ne_zero hrep]; exact ⟨_, (hJ.1 y u hu).2, rfl⟩⟩
    · refine le_antisymm (fun z hz => ?_) (sup_le inf_le_left inf_le_left)
      obtain ⟨u, hu, rfl⟩ := hz
      obtain ⟨u0, h0, u1, h1, rfl⟩ := G.exists_decomp u
      obtain ⟨c0, c1⟩ := comp_mem' hJ.2 hu h0 h1 rfl
      rw [map_add]
      exact Submodule.add_mem_sup ⟨⟨u0, c0, rfl⟩, pC_part h0⟩ ⟨⟨u1, c1, rfl⟩, pC_part h1⟩
  have hJB : J1 ≤ B := by rintro _ ⟨u, -, rfl⟩; exact pC_mem h C u
  let M : Submodule K B := J1.comap B.subtype
  have hM : IsGradedIdeal (GB one_ne_zero hrep) M := by
    refine ⟨fun y z hz => ⟨?_, ?_⟩, ?_⟩
    · show ((subMult μ _ (Bc_closed one_ne_zero hrep) y z : B) : V) ∈ J1
      rw [subMult_coe]; exact (hJ1.1 y z hz).1
    · show ((subMult μ _ (Bc_closed one_ne_zero hrep) z y : B) : V) ∈ J1
      rw [subMult_coe]; exact (hJ1.1 y z hz).2
    · refine le_antisymm (fun z hz => ?_) (sup_le inf_le_left inf_le_left)
      have hz' : (z : V) ∈ J1 ⊓ G.part 0 ⊔ J1 ⊓ G.part 1 := hJ1.2 ▸ hz
      obtain ⟨a, ⟨haJ, ha⟩, b, ⟨hbJ, hb⟩, hab⟩ := Submodule.mem_sup.1 hz'
      have e : z = ⟨a, hJB haJ⟩ + ⟨b, hJB hbJ⟩ := Subtype.ext (by simp [hab])
      rw [e]
      exact Submodule.add_mem_sup ⟨haJ, ha⟩ ⟨hbJ, hb⟩
  obtain ⟨-, hmax, hI, -, hiso⟩ := thm_B_class_one hlpx h hl hκ0
  by_cases hMt : M = ⊤
  · exfalso
    have hBJ : B ≤ J1 := fun v hv => by
      have : (⟨v, hv⟩ : B) ∈ M := hMt ▸ Submodule.mem_top
      exact this
    have hd : ∀ n, dser μ B n ≤ (dser μ J n).map (pC h C) := by
      intro n
      induction n with
      | zero => exact hBJ
      | succ n ih =>
        refine le_trans (prodSp_mono ih ih) (prodSp_le fun a ha b hb => ?_)
        obtain ⟨a', ha', rfl⟩ := ha
        obtain ⟨b', hb', rfl⟩ := hb
        rw [← pC_mul h C hC1 hC2]
        exact ⟨_, mul_mem_prodSp ha' hb', rfl⟩
    have hBs : IsSolvableI μ B := by
      obtain ⟨n, hn⟩ := hs
      exact ⟨n, eq_bot_iff.2 (le_trans (hd n) (by rw [hn, Submodule.map_bot]))⟩
    obtain ⟨Φ⟩ := hiso
    exact Bc_not_solvable one_ne_zero hrep _ hI.1 Φ (e := (1 : K)) (by simp) one_ne_zero hBs
  · have hle := hmax M hM hMt
    have hrn := mapB_rootNull (h := h) one_ne_zero hrep hM (fun y hy => hle hy)
    have hpB : piS h κ x ∈ B := le_biSup (prsD μ (G.part 0)) (show κ ∈ C from ⟨0, by simp⟩)
      (piS_mem h κ x)
    refine le_Rad h hrn ⟨⟨_, hpB⟩, ?_, rfl⟩
    exact ⟨piS h κ x, ideal_piS h hJ.1 κ hx, pC_of_mem h C hpB⟩

/-- **Remark `rem:solv`** (`δ = 1`): semisimple ⇔ `Rad(𝔄) = 0` -/
theorem ss_iff_Rad_one (hlpx : LPX K) (h : IsDNovSuper (1 : K) G) :
    IsSemisimpleS G ↔ Rad h = ⊥ :=
  ⟨Rad_eq_bot_of_ss h, fun hR I hI hs => eq_bot_iff.2 (hR ▸ solvable_le_Rad_one hlpx h hI hs)⟩

/-- a graded ideal of `𝔄` inside `𝔅_λ` is a graded ideal of `𝔅_λ` -/
lemma comap_graded {δ : K} {h : IsDNovSuper δ G} {l : Module.Dual K (G.part 0)} (hδ0 : δ ≠ 0)
    (hrep : IsRep h l) {J : Submodule K V} (hJ : IsGradedIdeal G J)
    (hJB : J ≤ Bc (μ := μ) (δ := δ) l) :
    IsGradedIdeal (GB hδ0 hrep) (J.comap (Bc (μ := μ) (δ := δ) l).subtype) := by
  refine ⟨fun y z hz => ⟨?_, ?_⟩, ?_⟩
  · show ((subMult μ _ (Bc_closed hδ0 hrep) y z : Bc (μ := μ) (δ := δ) l) : V) ∈ J
    rw [subMult_coe]; exact (hJ.1 y z hz).1
  · show ((subMult μ _ (Bc_closed hδ0 hrep) z y : Bc (μ := μ) (δ := δ) l) : V) ∈ J
    rw [subMult_coe]; exact (hJ.1 y z hz).2
  · refine le_antisymm (fun z hz => ?_) (sup_le inf_le_left inf_le_left)
    have hz' : (z : V) ∈ J ⊓ G.part 0 ⊔ J ⊓ G.part 1 := hJ.2 ▸ hz
    obtain ⟨a, ⟨haJ, ha⟩, b, ⟨hbJ, hb⟩, hab⟩ := Submodule.mem_sup.1 hz'
    have e : z = ⟨a, hJB haJ⟩ + ⟨b, hJB hbJ⟩ := Subtype.ext (by simp [hab])
    rw [e]
    exact Submodule.add_mem_sup ⟨haJ, ha⟩ ⟨hbJ, hb⟩

/-- `δ = 1`: the odd part lies in the radical -/
theorem odd_le_Rad_one (hlpx : LPX K) (h : IsDNovSuper (1 : K) G) : G.part 1 ≤ Rad h := by
  classical
  intro x hx
  rw [sum_piS h x]
  refine Submodule.sum_mem _ fun κ hκ => ?_
  by_cases hκ0 : κ = 0
  · subst hκ0; exact le_Rad h (A0_rootNull h one_ne_zero) (piS_mem h 0 x)
  have hrep := isRep_one h κ
  have hB : piS h κ x ∈ Bc (μ := μ) (δ := (1 : K)) κ :=
    le_biSup (prsD μ (G.part 0)) (show κ ∈ clsC (δ := (1 : K)) κ from ⟨0, by simp⟩) (piS_mem h κ x)
  have hrn := mapB_rootNull (h := h) one_ne_zero hrep
    (thm_B_class_one hlpx h ((mem_sroots h).1 hκ) hκ0).1 (fun y hy => hy)
  exact le_Rad h hrn ⟨⟨_, hB⟩, lext_odd _ (show (⟨piS h κ x, hB⟩ : Bc (μ := μ) (δ := (1 : K)) κ) ∈
    (GB one_ne_zero hrep).part 1 from piS_part h κ hx), rfl⟩

/-- **Corollary `cor:min`** (`δ = 1`): a minimal graded ideal `𝓘` with `𝓘² ≠ 0` lies in `𝔄₀`
and is `≅ ℂ` -/
theorem cor_min_one (hlpx : LPX K) (h : IsDNovSuper (1 : K) G) {I : Submodule K V}
    (hI : IsGradedIdeal G I) (hmin : ∀ J, IsGradedIdeal G J → J ≤ I → J = ⊥ ∨ J = I)
    (hsq : prodSp μ I I ≠ ⊥) :
    I ≤ G.part 0 ∧ Isom (subMult μ I fun x _ y hy => (hI.1 x y hy).1) (mulK K) := by
  classical
  have hsqI : prodSp μ I I = I :=
    ((hmin _ (lem_ss_A h hI) (prodSp_le fun a _ b hb => (hI.1 a b hb).1)).resolve_left hsq)
  have hd : ∀ n, dser μ I n = I := by
    intro n; induction n with
    | zero => rfl
    | succ n ih => rw [dser, ih, hsqI]
  have hI0 : I ≠ ⊥ := fun e => hsq (by rw [e]; exact eq_bot_iff.2 (prodSp_le fun a ha _ _ => by
    rw [Submodule.mem_bot] at ha; simp [ha]))
  have hgr : IsGradedIdeal G (I ⊓ Rad h) :=
    ⟨fun y x hx => ⟨⟨(hI.1 y x hx.1).1, ((Rad_ideal h).1 y x hx.2).1⟩,
      ⟨(hI.1 y x hx.1).2, ((Rad_ideal h).1 y x hx.2).2⟩⟩, graded_inf hI.2 (Rad_ideal h).2⟩
  have hR : I ⊓ Rad h = ⊥ := by
    rcases hmin _ hgr inf_le_left with e | e
    · exact e
    · exfalso
      obtain ⟨n, hn⟩ := Rad_solvable h
      apply hI0
      rw [← hd n, eq_bot_iff, ← hn]
      exact dser_mono (e ▸ inf_le_right) n
  refine ⟨fun x hx => ?_, ?_⟩
  · obtain ⟨x0, h0, x1, h1, rfl⟩ := G.exists_decomp x
    obtain ⟨c0, c1⟩ := comp_mem' hI.2 hx h0 h1 rfl
    have : x1 ∈ I ⊓ Rad h := ⟨c1, odd_le_Rad_one hlpx h h1⟩
    rw [hR, Submodule.mem_bot] at this
    rw [this, add_zero]; exact h0
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI0
  have hxR : x ∉ Rad h := fun hr => hx0 (by
    have : x ∈ I ⊓ Rad h := ⟨hx, hr⟩
    rwa [hR, Submodule.mem_bot] at this)
  obtain ⟨κ, hκ, hκR⟩ : ∃ κ ∈ sroots h, piS h κ x ∉ Rad h := by
    by_contra hc; push Not at hc
    exact hxR (by rw [sum_piS h x]; exact Submodule.sum_mem _ hc)
  have hκ0 : κ ≠ 0 := by
    rintro rfl; exact hκR (le_Rad h (A0_rootNull h one_ne_zero) (piS_mem h 0 x))
  have hrep := isRep_one h κ
  have hl := (mem_sroots h).1 hκ
  obtain ⟨hg, hmax, hI', -, hiso⟩ := thm_B_class_one hlpx h hl hκ0
  have hrn := mapB_rootNull (h := h) one_ne_zero hrep hg (fun y hy => hy)
  set C := clsC (δ := (1 : K)) κ
  have hpB : piS h κ x ∈ Bc (μ := μ) (δ := (1 : K)) κ :=
    le_biSup (prsD μ (G.part 0)) (show κ ∈ C from ⟨0, by simp⟩) (piS_mem h κ x)
  have Φ := min_iso_generic one_ne_zero hrep hl _ hI'.1 hrn.1
    (fun J hJ hJB hne => by
      have hM := comap_graded one_ne_zero hrep hJ hJB
      have hMt : J.comap (Bc (μ := μ) (δ := (1 : K)) κ).subtype ≠ ⊤ := by
        intro ht; apply hne
        refine le_antisymm hJB fun v hv => ?_
        have : (⟨v, hv⟩ : Bc (μ := μ) (δ := (1 : K)) κ) ∈ J.comap _ := ht ▸ Submodule.mem_top
        exact this
      intro v hv
      exact ⟨⟨v, hJB hv⟩, hmax _ hM hMt hv, rfl⟩)
    hI hmin (fun hle => hκR (le_Rad h hrn (hle ⟨piS h κ x, ideal_piS h hI.1 κ hx,
      pC_of_mem h C hpB⟩)))
  obtain ⟨Ψ⟩ := hiso
  exact Φ.trans' ⟨Ψ⟩

end DNov
