import DNov.WIso

/-!
# §3.1: Theorem B — the full decomposition for `δ ≠ 0`

A system of representatives of the classes of nonzero roots (one per class) and the internal direct
sum decomposition `𝔄 = 𝔄₀ ⊕ 𝔅₁ ⊕ … ⊕ 𝔅_r`.
-/

set_option linter.unusedSectionVars false

namespace DNov

open Module

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [IsAlgClosed K] [FiniteDimensional K V]
  [CharZero K] {δ : K} {μ : Mult K V} {G : Grading μ}

variable (h : IsDNovSuper δ G)

/-- the class (orbit) of a root under multiplication by powers of `δ` -/
def orbitR (κ : Module.Dual K (G.part 0)) : Set (Module.Dual K (G.part 0)) :=
  {κ' | κ' ∈ sroots h ∧ ∃ k : ℤ, κ' = δ ^ k • κ}

lemma orbitR_eq_of_mem (hδ0 : δ ≠ 0) {κ κ' : Module.Dual K (G.part 0)} (hk : ∃ k : ℤ, κ' = δ ^ k • κ) :
    orbitR h κ' = orbitR h κ := by
  obtain ⟨k, rfl⟩ := hk
  ext ν
  simp only [orbitR, Set.mem_setOf_eq]
  constructor
  · rintro ⟨hν, m, rfl⟩
    exact ⟨hν, m + k, by rw [smul_smul, ← zpow_add₀ hδ0]⟩
  · rintro ⟨hν, m, rfl⟩
    exact ⟨hν, m - k, by rw [smul_smul, ← zpow_add₀ hδ0, sub_add_cancel]⟩

open Classical in
/-- the representative of a class, depending only on the class -/
noncomputable def repO (hδ0 : δ ≠ 0) (O : Set (Module.Dual K (G.part 0))) : Module.Dual K (G.part 0) :=
  if hO : ∃ κ, κ ∈ sroots h ∧ κ ≠ 0 ∧ orbitR h κ = O then
    (exists_rep h hδ0 (Classical.choose_spec hO).1 (Classical.choose_spec hO).2.1).choose
  else 0

/-- the representative of the class of `κ` -/
noncomputable def repOf (hδ0 : δ ≠ 0) (κ : Module.Dual K (G.part 0)) : Module.Dual K (G.part 0) :=
  repO h hδ0 (orbitR h κ)

lemma rep_cls_of (hδ0 : δ ≠ 0) {ν κ : Module.Dual K (G.part 0)} (hν1 : ν ∈ sroots h) (hν2 : ν ≠ 0)
    (hκ : κ ∈ sroots h) (horb : orbitR h ν = orbitR h κ) :
    κ ∈ clsC (δ := δ) (exists_rep h hδ0 hν1 hν2).choose := by
  obtain ⟨-, hrep, hνc⟩ := (exists_rep h hδ0 hν1 hν2).choose_spec
  generalize (exists_rep h hδ0 hν1 hν2).choose = lam at *
  have hκν : κ ∈ orbitR h ν := by rw [horb]; exact ⟨hκ, 0, by simp⟩
  obtain ⟨-, k, hk⟩ := hκν
  obtain ⟨n, hn⟩ := hνc
  apply hrep κ hκ
  refine ⟨k - n, ?_⟩
  rw [hk, ← hn, smul_smul, inv_pow, ← zpow_natCast, ← zpow_neg, ← zpow_add₀ hδ0]
  rw [sub_eq_add_neg]

lemma repOf_spec (hδ0 : δ ≠ 0) {κ : Module.Dual K (G.part 0)} (hκ : κ ∈ sroots h) (hκ0 : κ ≠ 0) :
    repOf h hδ0 κ ∈ sroots h ∧ IsRep h (repOf h hδ0 κ) ∧ κ ∈ clsC (δ := δ) (repOf h hδ0 κ) := by
  classical
  have hO : ∃ ν, ν ∈ sroots h ∧ ν ≠ 0 ∧ orbitR h ν = orbitR h κ := ⟨κ, hκ, hκ0, rfl⟩
  unfold repOf repO
  rw [dif_pos hO]
  have hν := Classical.choose_spec hO
  exact ⟨(exists_rep h hδ0 hν.1 hν.2.1).choose_spec.1, (exists_rep h hδ0 hν.1 hν.2.1).choose_spec.2.1,
    rep_cls_of h hδ0 hν.1 hν.2.1 hκ hν.2.2⟩

lemma repOf_eq (hδ0 : δ ≠ 0) {κ κ' : Module.Dual K (G.part 0)} (hk : ∃ k : ℤ, κ' = δ ^ k • κ) :
    repOf h hδ0 κ' = repOf h hδ0 κ := by
  unfold repOf; rw [orbitR_eq_of_mem h hδ0 hk]

/-- the system of representatives -/
noncomputable def repSys (hδ0 : δ ≠ 0) : Finset (Module.Dual K (G.part 0)) :=
  open Classical in ((sroots h).filter (· ≠ 0)).image (repOf h hδ0)

lemma repSys_spec (hδ0 : δ ≠ 0) {l : Module.Dual K (G.part 0)} (hl : l ∈ repSys h hδ0) :
    l ∈ sroots h ∧ IsRep h l ∧ l ≠ 0 ∧ repOf h hδ0 l = l := by
  classical
  simp only [repSys, Finset.mem_image, Finset.mem_filter] at hl
  obtain ⟨κ, ⟨hκ, hκ0⟩, rfl⟩ := hl
  obtain ⟨hr, hrep, ⟨n, hn⟩⟩ := repOf_spec h hδ0 hκ hκ0
  simp only at hn
  refine ⟨hr, hrep, fun h0 => hκ0 (by rw [← hn, h0, smul_zero]), ?_⟩
  refine repOf_eq h hδ0 (κ := κ) (κ' := repOf h hδ0 κ) ⟨n, ?_⟩
  conv_rhs => rw [← hn]
  rw [smul_smul, inv_pow, zpow_natCast, mul_inv_cancel₀ (pow_ne_zero _ hδ0), one_smul]

lemma repSys_disjoint (hδ0 : δ ≠ 0) {l l' : Module.Dual K (G.part 0)} (hl : l ∈ repSys h hδ0)
    (hl' : l' ∈ repSys h hδ0) (hne : l ≠ l') : Disjoint (clsC (δ := δ) l) (clsC (δ := δ) l') := by
  rw [Set.disjoint_left]
  rintro _ ⟨n, rfl⟩ ⟨m, hm⟩
  simp only at hm
  apply hne
  rw [← (repSys_spec h hδ0 hl).2.2.2, ← (repSys_spec h hδ0 hl').2.2.2]
  refine (repOf_eq h hδ0 ⟨(m : ℤ) - n, ?_⟩).symm
  have : l' = δ ^ m • (δ⁻¹) ^ n • l := by
    rw [← hm, smul_smul, inv_pow, mul_inv_cancel₀ (pow_ne_zero _ hδ0), one_smul]
  rw [this, smul_smul, inv_pow, ← zpow_natCast δ m, ← zpow_natCast δ n, ← zpow_neg,
    ← zpow_add₀ hδ0, sub_eq_add_neg]

lemma mem_cls_repOf (hδ0 : δ ≠ 0) {κ : Module.Dual K (G.part 0)} (hκ : κ ∈ sroots h) (hκ0 : κ ≠ 0) :
    repOf h hδ0 κ ∈ repSys h hδ0 ∧ κ ∈ clsC (δ := δ) (repOf h hδ0 κ) := by
  classical
  exact ⟨Finset.mem_image.2 ⟨κ, Finset.mem_filter.2 ⟨hκ, hκ0⟩, rfl⟩, (repOf_spec h hδ0 hκ hκ0).2.2⟩

/-- **Theorem B** (A), decomposition: `𝔄 = 𝔄₀ ⊕ ⨁_{λ} 𝔅_λ` over a system of representatives -/
theorem thm_B_decomp (hδ0 : δ ≠ 0) :
    let F : Option (repSys h hδ0) → Submodule K V :=
      fun o => o.elim (prsD μ (G.part 0) 0) fun l => Bc (μ := μ) (δ := δ) l.1
    iSup F = ⊤ ∧ iSupIndep F := by
  classical
  intro F
  -- `F o = clsB (S o)` with pairwise disjoint index sets
  let S : Option (repSys h hδ0) → Set (Module.Dual K (G.part 0)) :=
    fun o => o.elim {0} fun l => clsC (δ := δ) l.1
  have hFS : ∀ o, F o = clsB (μ := μ) (S o) := by
    rintro (_ | l)
    · simp [F, S, clsB]
    · rfl
  have hSdis : ∀ o o', o ≠ o' → Disjoint (S o) (S o') := by
    have h0 : ∀ l : repSys h hδ0, (0 : Module.Dual K (G.part 0)) ∉ clsC (δ := δ) l.1 := by
      rintro l ⟨n, hn⟩
      simp only at hn
      apply (repSys_spec h hδ0 l.2).2.2.1
      have := congrArg (fun f => δ ^ n • f) hn
      simpa [smul_smul, inv_pow, mul_inv_cancel₀ (pow_ne_zero _ hδ0)] using this
    rintro (_ | l) (_ | l') hne
    · exact absurd rfl hne
    · simpa [S, Set.disjoint_singleton_left] using h0 l'
    · simpa [S, Set.disjoint_singleton_right] using h0 l
    · exact repSys_disjoint h hδ0 l.2 l'.2 (fun e => hne (by rw [Subtype.ext e]))
  refine ⟨?_, ?_⟩
  · rw [eq_top_iff, ← (prs_decomp (pcomm_even h)).1]
    refine iSup_le fun κ => ?_
    by_cases hκr : κ ∈ sroots h
    · by_cases hκ0 : κ = 0
      · subst hκ0; exact le_iSup_of_le none le_rfl
      · obtain ⟨hR, hc⟩ := mem_cls_repOf h hδ0 hκr hκ0
        exact le_iSup_of_le (some ⟨_, hR⟩) (le_biSup (prsD μ (G.part 0)) hc)
    · rw [(mem_sroots h).not, not_not] at hκr; rw [hκr]; exact bot_le
  · intro o
    rw [hFS o]
    refine Disjoint.mono_right ?_ (clsB_disjoint h (S o))
    refine iSup₂_le fun o' ho' => ?_
    rw [hFS o']
    exact biSup_mono fun κ hκ => Set.disjoint_left.1 (hSdis o o' (Ne.symm ho')) |> fun hd =>
      fun hκo => hd hκo hκ

section isom

variable {W X : Type*} [AddCommGroup W] [Module K W] [AddCommGroup X] [Module K X]

lemma Isom.symm' {μ₁ : Mult K V} {μ₂ : Mult K W} (h : Isom μ₁ μ₂) : Isom μ₂ μ₁ := by
  obtain ⟨φ⟩ := h
  exact ⟨⟨φ.e.symm, fun x y => by
    apply φ.e.injective; rw [φ.map_mul]; simp⟩⟩

lemma Isom.trans' {μ₁ : Mult K V} {μ₂ : Mult K W} {μ₃ : Mult K X} (h₁ : Isom μ₁ μ₂)
    (h₂ : Isom μ₂ μ₃) : Isom μ₁ μ₃ := by
  obtain ⟨φ⟩ := h₁; obtain ⟨ψ⟩ := h₂
  exact ⟨⟨φ.e.trans ψ.e, fun x y => by simp [φ.map_mul, ψ.map_mul]⟩⟩

/-- `𝔅 ≅ 𝔅/0` -/
lemma isom_quot_bot {μ₁ : Mult K W} {I : Submodule K W} (hI : IsIdeal μ₁ I) (h0 : I = ⊥) :
    Isom μ₁ (quotMult μ₁ I hI) :=
  ⟨⟨Submodule.quotEquivOfEqBot I h0 |>.symm, fun x y => by
    apply (Submodule.quotEquivOfEqBot I h0).injective
    simp only [LinearEquiv.apply_symm_apply]
    rw [show quotMult μ₁ I hI ((Submodule.quotEquivOfEqBot I h0).symm x)
        ((Submodule.quotEquivOfEqBot I h0).symm y) = Submodule.Quotient.mk (μ₁ x y) from by
      rw [show (Submodule.quotEquivOfEqBot I h0).symm x = Submodule.Quotient.mk x from rfl,
        show (Submodule.quotEquivOfEqBot I h0).symm y = Submodule.Quotient.mk y from rfl, quotMult_mk]]
    rfl⟩⟩

end isom

section radDecomp

variable (hδ0 : δ ≠ 0) (hδ1 : δ ≠ 1)

/-- `𝓘_λ` for a representative -/
noncomputable def IclsR (l : repSys h hδ0) : Submodule K V :=
  Icls hδ0 (repSys_spec h hδ0 l.2).2.1 ((mem_sroots h).1 (repSys_spec h hδ0 l.2).1)
    (repSys_spec h hδ0 l.2).2.2.1 hδ1

/-- **Theorem B** (B), decomposition of the radical: `Rad(𝔄) = 𝔄₀ ⊕ ⨁_λ 𝓘_λ` (`δ ∉ {0,1}`) -/
theorem thm_B_rad : Rad h = prsD μ (G.part 0) 0 ⊔ ⨆ l : repSys h hδ0, IclsR h hδ0 hδ1 l := by
  refine le_antisymm (fun x hx => ?_) (sup_le (le_Rad h (A0_rootNull h hδ0))
    (iSup_le fun l => le_Rad h (Icls_rootNull _ _ _ _ _)))
  rw [sum_piS h x]
  refine Submodule.sum_mem _ fun κ hκ => ?_
  by_cases hκ0 : κ = 0
  · subst hκ0; exact Submodule.mem_sup_left (piS_mem h 0 x)
  obtain ⟨hR, hc⟩ := mem_cls_repOf h hδ0 hκ hκ0
  set lR : repSys h hδ0 := ⟨_, hR⟩
  have hspec := repSys_spec h hδ0 hR
  have hI := (Rad_iff h hδ0 hδ1 x).1 hx _ hspec.2.1 ((mem_sroots h).1 hspec.1) hspec.2.2.1
  have hπ : piS h κ (pC h (clsC (δ := δ) lR.1) x) = piS h κ x := by
    have := sub_pC_mem h (clsC (δ := δ) lR.1) x
    have h2 := piS_sup_zero h (clsC (δ := δ) lR.1)ᶜ (show κ ∉ (clsC (δ := δ) lR.1)ᶜ by simpa using hc) this
    rw [map_sub, sub_eq_zero] at h2; exact h2.symm
  refine Submodule.mem_sup_right (Submodule.mem_iSup_of_mem lR ?_)
  rw [← hπ]
  exact ideal_piS h (Icls_rootNull _ _ _ _ _).1.1 κ hI

include hδ1 in
/-- **Theorem D** (A), `δ ∉ {0,1}`: a semisimple superalgebra is the direct sum of the ideals
`𝔅_λ` (`λ` running over a system of representatives), and each `𝔅_λ` is `≅ ℂ` or (`δ = −1`) `≅ 𝐒₂` -/
theorem thm_D_A (hss : IsSemisimpleS G) :
    G.part 1 = ⊥ ∧ prsD μ (G.part 0) 0 = ⊥ ∧
    (iSup (fun l : repSys h hδ0 => Bc (μ := μ) (δ := δ) l.1) = ⊤) ∧
    iSupIndep (fun l : repSys h hδ0 => Bc (μ := μ) (δ := δ) l.1) ∧
    ∀ l : repSys h hδ0,
      Isom (subMult μ _ (Bc_closed (h := h) hδ0 (repSys_spec h hδ0 l.2).2.1)) (mulK K) ∨
      (δ = -1 ∧ Isom (subMult μ _ (Bc_closed (h := h) hδ0 (repSys_spec h hδ0 l.2).2.1)) (S2 (K := K))) := by
  obtain ⟨hodd, hA0⟩ := thm_D_odd h hss hδ0 hδ1
  obtain ⟨hsup, hind⟩ := thm_B_decomp h hδ0
  refine ⟨hodd, hA0, ?_, ?_, fun l => ?_⟩
  · rw [eq_top_iff, ← hsup]
    refine iSup_le fun o => ?_
    cases o with
    | none => simp [hA0]
    | some l => exact le_iSup_of_le l le_rfl
  · exact hind.comp (fun a b e => Option.some_injective _ e)
  · have hspec := repSys_spec h hδ0 l.2
    set SK := classKey hδ0 hspec.2.1 ((mem_sroots h).1 hspec.1) hspec.2.2.1 hδ1
    -- `𝓘 = 0` in `𝔅`
    have hR := Rad_eq_bot_of_ss h hss
    have hIb : SK.I = ⊥ := by
      rw [eq_bot_iff]
      intro u hu
      have : (u : V) ∈ Rad h := le_Rad h (Icls_rootNull hδ0 hspec.2.1 ((mem_sroots h).1 hspec.1)
        hspec.2.2.1 hδ1) ⟨u, hu, rfl⟩
      rw [hR, Submodule.mem_bot] at this
      exact (Submodule.mem_bot _).2 (Subtype.ext this)
    have hq := (thm_B_class hδ0 hspec.2.1 ((mem_sroots h).1 hspec.1) hspec.2.2.1 hδ1).2.2
    rcases hq with hq | ⟨hm, hq⟩
    · exact Or.inl ((isom_quot_bot SK.I_ideal hIb).trans' hq)
    · exact Or.inr ⟨hm, (isom_quot_bot SK.I_ideal hIb).trans' hq⟩

end radDecomp

end DNov
