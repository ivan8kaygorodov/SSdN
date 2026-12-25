import DNov.SubSuper

/-!
# §3.1: `lem:dec`, `lem:snov`, Theorem B
-/

set_option linter.unusedSectionVars false

namespace DNov

open Module Module.End

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [IsAlgClosed K] [FiniteDimensional K V]
  [CharZero K] {δ : K} {μ : Mult K V} {G : Grading μ}

section classes

variable (h : IsDNovSuper δ G) (C : Set (Module.Dual K (G.part 0)))

/-- `𝔅_C = ⨆_{κ ∈ C} 𝔄_κ` -/
def clsB : Submodule K V := ⨆ κ ∈ C, prsD μ (G.part 0) κ

include h in
lemma clsB_disjoint : Disjoint (clsB (μ := μ) C) (clsB (μ := μ) Cᶜ) := by
  rw [disjoint_iff, eq_bot_iff]
  intro x hx
  rw [Submodule.mem_inf] at hx
  rw [Submodule.mem_bot, sum_piS h x]
  refine Finset.sum_eq_zero fun κ _ => ?_
  by_cases hκ : κ ∈ C
  · exact piS_sup_zero h Cᶜ (by simpa using hκ) hx.2
  · exact piS_sup_zero h C hκ hx.1

include h in
lemma clsB_sup : clsB (μ := μ) C ⊔ clsB (μ := μ) Cᶜ = ⊤ := by
  rw [eq_top_iff, ← (prs_decomp (pcomm_even h)).1]
  refine iSup_le fun κ => ?_
  by_cases hκ : κ ∈ C
  · exact le_sup_of_le_left (le_biSup (prsD μ (G.part 0)) hκ)
  · exact le_sup_of_le_right (le_biSup (prsD μ (G.part 0)) (show κ ∈ Cᶜ from hκ))

variable (hC1 : ∀ κ0 ∈ C, κ0 ∈ sroots h → ∀ κ, κ ∉ C → κ ∈ sroots h → κ0 ≠ δ • κ)
  (hC2 : ∀ κ0, κ0 ∉ C → κ0 ∈ sroots h → ∀ κ ∈ C, κ ∈ sroots h → κ0 ≠ δ • κ)

include h hC1 in
lemma clsB_ideal : IsGradedIdeal G (clsB (μ := μ) C) := lem_sroot_ideal h C hC1

include h hC2 in
lemma clsBc_ideal : IsGradedIdeal G (clsB (μ := μ) Cᶜ) :=
  lem_sroot_ideal h Cᶜ fun κ0 hκ0 h0r κ hκ hκr => hC2 κ0 hκ0 h0r κ (by simpa using hκ) hκr

include h hC1 hC2 in
lemma clsB_mul_zero {x y : V} (hx : x ∈ clsB (μ := μ) C) (hy : y ∈ clsB (μ := μ) Cᶜ) :
    μ x y = 0 ∧ μ y x = 0 := by
  have hB := (clsB_ideal h C hC1).1
  have hBc := (clsBc_ideal h C hC2).1
  have hd := Submodule.disjoint_def.1 (clsB_disjoint h C)
  exact ⟨hd _ (hB y x hx).2 (hBc x y hy).1, hd _ (hB y x hx).1 (hBc x y hy).2⟩


include h hC1 hC2 in
/-- even elements decompose along `𝔄 = 𝔅 ⊕ 𝔅ᶜ` with an even `𝔅`-component -/
lemma even_decomp : ∀ y : G.part 0, ∃ yb : (subGrading G (clsB (μ := μ) C)
      (fun x hx y _ => ((clsB_ideal h C hC1).1 y x hx).2) (clsB_ideal h C hC1).2).part 0,
      (y : V) - ((yb : clsB (μ := μ) C) : V) ∈ clsB (μ := μ) Cᶜ := by
  let B := clsB (μ := μ) C
  let Bc := clsB (μ := μ) Cᶜ
  have hcl : ∀ x ∈ B, ∀ y ∈ B, μ x y ∈ B := fun x hx y _ => ((clsB_ideal h C hC1).1 y x hx).2
  let GB := subGrading G B hcl (clsB_ideal h C hC1).2
  have hsup := clsB_sup h C
  have hdis := clsB_disjoint h C
  have hBgr := (clsB_ideal h C hC1).2
  have hBcgr := (clsBc_ideal h C hC2).2
  intro y
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 (hsup ▸ Submodule.mem_top : (y : V) ∈ B ⊔ Bc)
  have ha' : a ∈ B ⊓ G.part 0 ⊔ B ⊓ G.part 1 := hBgr ▸ ha
  have hb' : b ∈ Bc ⊓ G.part 0 ⊔ Bc ⊓ G.part 1 := hBcgr ▸ hb
  obtain ⟨a0, ⟨ha0B, ha0⟩, a1, ⟨ha1B, ha1⟩, rfl⟩ := Submodule.mem_sup.1 ha'
  obtain ⟨b0, ⟨hb0B, hb0⟩, b1, ⟨hb1B, hb1⟩, rfl⟩ := Submodule.mem_sup.1 hb'
  -- the odd part `a1 + b1` vanishes
  have hodd : a1 + b1 = 0 := by
    have e : a1 + b1 = (y : V) - (a0 + b0) := by rw [← hab]; abel
    have m0 : a1 + b1 ∈ G.part 0 := e ▸ Submodule.sub_mem _ y.2 (Submodule.add_mem _ ha0 hb0)
    exact G.mem_both m0 (by simpa using Submodule.add_mem _ ha1 hb1)
  have ha1z : a1 = 0 := by
    have : a1 = -b1 := eq_neg_of_add_eq_zero_left hodd
    exact Submodule.disjoint_def.1 hdis _ ha1B (this ▸ Submodule.neg_mem _ hb1B)
  refine ⟨⟨⟨a0, ha0B⟩, ha0⟩, ?_⟩
  have : (y : V) - a0 = b0 + b1 := by rw [← hab, ha1z]; abel
  rw [show ((⟨⟨a0, ha0B⟩, ha0⟩ : GB.part 0) : B) = ⟨a0, ha0B⟩ from rfl]
  simp only; rw [this]; exact Submodule.add_mem _ hb0B hb1B

include h hC1 hC2 in
/-- `lem:dec` (B): every root of the superalgebra `𝔅_C` is the restriction of a root of `𝔄` in
`C` -/
theorem root_restrict (κ' : Module.Dual K ((subGrading G (clsB (μ := μ) C)
      (fun x hx y _ => ((clsB_ideal h C hC1).1 y x hx).2) (clsB_ideal h C hC1).2).part 0))
    (hκ' : prsD (subMult μ (clsB (μ := μ) C) (fun x hx y _ => ((clsB_ideal h C hC1).1 y x hx).2))
      _ κ' ≠ ⊥) :
    ∃ κ ∈ C, prsD μ (G.part 0) κ ≠ ⊥ ∧ ∀ y, κ' y = κ ⟨((y : clsB C) : V), y.2⟩ := by
  let B := clsB (μ := μ) C
  let Bc := clsB (μ := μ) Cᶜ
  have hcl : ∀ x ∈ B, ∀ y ∈ B, μ x y ∈ B := fun x hx y _ => ((clsB_ideal h C hC1).1 y x hx).2
  let GB := subGrading G B hcl (clsB_ideal h C hC1).2
  have hsup := clsB_sup h C
  have hdis := clsB_disjoint h C
  have hBgr := (clsB_ideal h C hC1).2
  have hBcgr := (clsBc_ideal h C hC2).2
  have hdec := even_decomp h C hC1 hC2
  choose yb hyb using hdec
  have hR : ∀ (v : V), v ∈ B → ∀ y : G.part 0, μ v y = μ v ((yb y : B) : V) := by
    intro v hv y
    have := (clsB_mul_zero h C hC1 hC2 hv (hyb y)).1
    rw [map_sub, sub_eq_zero] at this; exact this
  -- a nonzero vector of the root subspace of `𝔅`
  obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hκ'
  let χ : G.part 0 → K := fun y => κ' (yb y)
  have hu' : ((u : B) : V) ∈ prs μ (G.part 0) χ := by
    rw [mem_prs]
    intro y
    obtain ⟨k, hk⟩ := (mem_prs.1 hu) (yb y)
    refine ⟨k, ?_⟩
    have e : ∀ (j : ℕ) (w : B), (((R (subMult μ B hcl) (yb y) - κ' (yb y) • (1 : End K B)) ^ j) w : V) =
        ((R μ y - χ y • (1 : End K V)) ^ j) w := by
      intro j
      induction j with
      | zero => intro w; simp
      | succ j ih =>
        intro w
        simp only [pow_succ', Module.End.mul_apply]
        rw [← ih]
        simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, R_apply,
          Submodule.coe_sub, Submodule.coe_smul, subMult_coe, χ]
        rw [hR _ (Submodule.coe_mem _) y]
    rw [← e, hk]; rfl
  have hu0' : ((u : B) : V) ≠ 0 := fun e => hu0 (Subtype.ext e)
  let l := prs_toDual (pcomm_even h) hu' hu0'
  have hul : ((u : B) : V) ∈ prsD μ (G.part 0) l := hu'
  have hlC : l ∈ C := by
    by_contra hn
    apply hu0'
    have : prsD μ (G.part 0) l ≤ Bc := le_biSup (prsD μ (G.part 0)) (show l ∈ Cᶜ from hn)
    exact Submodule.disjoint_def.1 hdis _ (u : B).2 (this hul)
  refine ⟨l, hlC, fun h0 => hu0' (by rw [h0] at hul; simpa using hul), fun y => ?_⟩
  -- for `y ∈ 𝔅₀` the chosen component is `y` itself
  have hy : yb ⟨((y : B) : V), y.2⟩ = y := by
    have h1 := hyb ⟨((y : B) : V), y.2⟩
    have h2 : (((y : B) : V) - ((yb ⟨((y : B) : V), y.2⟩ : B) : V)) ∈ B :=
      Submodule.sub_mem _ (y : B).2 (yb _ : B).2
    have := Submodule.disjoint_def.1 hdis _ h2 h1
    exact Subtype.ext (Subtype.ext (sub_eq_zero.1 this).symm)
  show κ' y = χ ⟨((y : B) : V), y.2⟩
  simp only [χ, hy]

end classes

section rep

variable (h : IsDNovSuper δ G) (l : Module.Dual K (G.part 0))

/-- the class `{δ^{-n} λ : n ≥ 0}` -/
def clsC : Set (Module.Dual K (G.part 0)) := Set.range fun n : ℕ => (δ⁻¹) ^ n • l

/-- `λ` is a representative of its class: every root `δ^k λ`, `k ∈ ℤ`, is `δ^{-n} λ`, `n ≥ 0` -/
def IsRep : Prop := ∀ κ ∈ sroots h, (∃ k : ℤ, κ = (δ ^ k) • l) → κ ∈ clsC (δ := δ) l

variable {h l}

lemma clsC_hC1 (hδ : δ ≠ 0) : ∀ κ0 ∈ clsC (δ := δ) l, κ0 ∈ sroots h → ∀ κ, κ ∉ clsC (δ := δ) l →
    κ ∈ sroots h → κ0 ≠ δ • κ := by
  rintro κ0 ⟨j, rfl⟩ - κ hκ - e
  simp only at e
  apply hκ
  refine ⟨j + 1, ?_⟩
  have : κ = δ⁻¹ • (δ⁻¹) ^ j • l := by rw [e, smul_smul, inv_mul_cancel₀ hδ, one_smul]
  simp only [this, smul_smul, pow_succ']

lemma clsC_hC2 (hδ : δ ≠ 0) (hrep : IsRep h l) : ∀ κ0, κ0 ∉ clsC (δ := δ) l → κ0 ∈ sroots h →
    ∀ κ ∈ clsC (δ := δ) l, κ ∈ sroots h → κ0 ≠ δ • κ := by
  rintro κ0 hκ0 hr κ ⟨j, rfl⟩ - e
  simp only at e
  apply hκ0
  refine hrep κ0 hr ⟨1 - j, ?_⟩
  rw [e, smul_smul, inv_pow, ← zpow_natCast, ← zpow_neg, ← zpow_one_add₀ hδ]
  rw [sub_eq_add_neg]

end rep

section clskey

variable {h : IsDNovSuper δ G} {l : Module.Dual K (G.part 0)} (hδ0 : δ ≠ 0) (hrep : IsRep h l)

/-- the class ideal `𝔅 = ∑ 𝔄_{δ^{-n} λ}` -/
abbrev Bc (l : Module.Dual K (G.part 0)) : Submodule K V := clsB (μ := μ) (clsC (δ := δ) l)

include hδ0 hrep in
lemma Bc_ideal : IsGradedIdeal G (Bc (μ := μ) (δ := δ) l) :=
  clsB_ideal h _ (clsC_hC1 hδ0)

include hδ0 hrep in
lemma Bc_closed : ∀ x ∈ Bc (μ := μ) (δ := δ) l, ∀ y ∈ Bc (μ := μ) (δ := δ) l,
    μ x y ∈ Bc (μ := μ) (δ := δ) l :=
  fun x hx y _ => ((Bc_ideal hδ0 hrep).1 y x hx).2

/-- the grading of `𝔅` -/
abbrev GB : Grading (subMult μ (Bc (μ := μ) (δ := δ) l) (Bc_closed hδ0 hrep)) :=
  subGrading G _ (Bc_closed hδ0 hrep) (Bc_ideal hδ0 hrep).2

lemma hB : IsDNovSuper δ (GB hδ0 hrep) := isDNovSuper_sub h _ _ _

/-- `𝔅₀ → 𝔄₀` -/
def ι0 : (GB hδ0 hrep).part 0 →ₗ[K] G.part 0 where
  toFun y := ⟨((y : Bc (μ := μ) (δ := δ) l) : V), y.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- `λ|_𝔅` -/
def lB : Module.Dual K ((GB hδ0 hrep).part 0) := l ∘ₗ ι0 hδ0 hrep

variable (hl : prsD μ (G.part 0) l ≠ ⊥) (hl0 : l ≠ 0)

include hl in
lemma lB_prs : prsD (subMult μ _ (Bc_closed hδ0 hrep)) ((GB hδ0 hrep).part 0) (lB hδ0 hrep) ≠ ⊥ := by
  obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hl
  have huB : u ∈ Bc (μ := μ) (δ := δ) l := le_biSup (prsD μ (G.part 0)) (⟨0, by simp⟩ : l ∈ clsC l) hu
  intro hbot
  apply hu0
  have hm : (⟨u, huB⟩ : Bc (μ := μ) (δ := δ) l) ∈
      prsD (subMult μ _ (Bc_closed hδ0 hrep)) ((GB hδ0 hrep).part 0) (lB hδ0 hrep) := by
    rw [prsD, mem_prs]
    intro y
    obtain ⟨k, hk⟩ := (mem_prs.1 hu) (ι0 hδ0 hrep y)
    refine ⟨k, Subtype.ext ?_⟩
    have e : ∀ (j : ℕ) (w : Bc (μ := μ) (δ := δ) l),
        (((R (subMult μ _ (Bc_closed hδ0 hrep)) y - lB hδ0 hrep y •
          (1 : End K (Bc (μ := μ) (δ := δ) l))) ^ j) w : V) =
        ((R μ (ι0 hδ0 hrep y) - l (ι0 hδ0 hrep y) • (1 : End K V)) ^ j) w := by
      intro j
      induction j with
      | zero => intro w; simp
      | succ j ih =>
        intro w
        simp only [pow_succ', Module.End.mul_apply]
        rw [← ih]
        simp [lB, ι0]
    rw [e]; simpa using hk
  rw [hbot, Submodule.mem_bot] at hm
  simpa using congrArg Subtype.val hm

include hl hl0 in
lemma lB_ne : lB hδ0 hrep ≠ 0 := by
  intro h0
  apply hl0
  have hC1 := clsC_hC1 (h := h) (l := l) hδ0
  have hC2 := clsC_hC2 (h := h) hδ0 hrep
  obtain ⟨w, hw, hw0, -, hwe⟩ := lem_snil_eigvec h l hl
  have hwB : w ∈ Bc (μ := μ) (δ := δ) l := le_biSup (prsD μ (G.part 0)) (⟨0, by simp⟩ : l ∈ clsC l) hw
  ext y
  obtain ⟨yb, hyb⟩ := even_decomp h _ hC1 hC2 y
  have hc : l ⟨(y : V) - ((yb : Bc (μ := μ) (δ := δ) l) : V), Submodule.sub_mem _ y.2 yb.2⟩ = 0 := by
    have hz := (clsB_mul_zero h _ hC1 hC2 hwB hyb).1
    rw [hwe] at hz
    have h2 := (smul_eq_zero.1 hz).resolve_right hw0
    rwa [show lext G l ((y : V) - ((yb : Bc (μ := μ) (δ := δ) l) : V)) =
      l ⟨(y : V) - ((yb : Bc (μ := μ) (δ := δ) l) : V), Submodule.sub_mem _ y.2 yb.2⟩ from
      lext_even l ⟨_, _⟩] at h2
  have hb : l (ι0 hδ0 hrep yb) = 0 := by
    have := congrArg (fun f => f yb) h0; simpa [lB] using this
  have e : y = ⟨(y : V) - ((yb : Bc (μ := μ) (δ := δ) l) : V), Submodule.sub_mem _ y.2 yb.2⟩ +
      ι0 hδ0 hrep yb := Subtype.ext (by simp [ι0])
  rw [e, map_add, hc, hb, add_zero]; rfl

include hl hl0 in
lemma lB_hΛ : ∀ κ' ∈ sroots (hB hδ0 hrep), ∃ k : ℕ, κ' = (δ⁻¹) ^ k • lB hδ0 hrep := by
  intro κ' hκ'
  obtain ⟨κ, ⟨n, rfl⟩, -, hκ⟩ := root_restrict h (clsC l) (clsC_hC1 hδ0) (clsC_hC2 hδ0 hrep) κ'
    ((mem_sroots (hB hδ0 hrep)).1 hκ')
  refine ⟨n, LinearMap.ext fun y => ?_⟩
  rw [hκ y]; rfl

/-- the key-lemma data on the class ideal `𝔅` (for `δ ∉ {0,1}`) -/
noncomputable def classKey (hδ1 : δ ≠ 1) : SKeySet (hB hδ0 hrep) where
  l := lB hδ0 hrep
  z0 := (exists_z (lB_ne hδ0 hrep hl hl0)).choose
  hδ0 := hδ0
  hδ1 := hδ1
  hl := lB_prs hδ0 hrep hl
  hz0 := (exists_z (lB_ne hδ0 hrep hl hl0)).choose_spec
  hΛ := lB_hΛ hδ0 hrep hl hl0

end clskey

section clsthm

variable {h : IsDNovSuper δ G} {l : Module.Dual K (G.part 0)} (hδ0 : δ ≠ 0) (hrep : IsRep h l)
  (hl : prsD μ (G.part 0) l ≠ ⊥) (hl0 : l ≠ 0) (hδ1 : δ ≠ 1)

/-- the maximal graded ideal `𝓘 ⊆ 𝔅` as a subspace of `𝔄` -/
noncomputable def Icls : Submodule K V :=
  (classKey hδ0 hrep hl hl0 hδ1).I.map (Bc (μ := μ) (δ := δ) l).subtype

include hrep in
lemma Icls_le : Icls hδ0 hrep hl hl0 hδ1 ≤ Bc (μ := μ) (δ := δ) l := by
  rintro _ ⟨x, -, rfl⟩; exact x.2

/-- Theorem B for one class (`δ ∉ {0,1}`): `𝓘` is the unique maximal graded ideal of `𝔅` (as a
graded ideal of `𝔄`), it contains `𝔅₁`, and `𝔅/𝓘 ≅ ℂ` or (`δ = −1`) `𝔅/𝓘 ≅ 𝐒₂` -/
theorem thm_B_class :
    (∀ J : Submodule K V, IsGradedIdeal G J → J ≤ Bc (μ := μ) (δ := δ) l →
      J ≠ Bc (μ := μ) (δ := δ) l → J ≤ Icls hδ0 hrep hl hl0 hδ1) ∧
    (Bc (μ := μ) (δ := δ) l ⊓ G.part 1 ≤ Icls hδ0 hrep hl hl0 hδ1) ∧
    (Isom (quotMult _ _ (classKey hδ0 hrep hl hl0 hδ1).I_ideal) (mulK K) ∨
      (δ = -1 ∧ Isom (quotMult _ _ (classKey hδ0 hrep hl hl0 hδ1).I_ideal) (S2 (K := K)))) := by
  set SK := classKey hδ0 hrep hl hl0 hδ1
  refine ⟨fun J hJ hJB hne => ?_, fun x ⟨hxB, hx1⟩ => ?_, ?_⟩
  · let J' : Submodule K (Bc (μ := μ) (δ := δ) l) := J.comap (Bc (μ := μ) (δ := δ) l).subtype
    have hJ' : IsGradedIdeal (GB hδ0 hrep) J' := by
      refine ⟨fun y x hx => ⟨?_, ?_⟩, ?_⟩
      · show ((subMult μ _ (Bc_closed hδ0 hrep) y x : Bc (μ := μ) (δ := δ) l) : V) ∈ J
        rw [subMult_coe]; exact (hJ.1 y x hx).1
      · show ((subMult μ _ (Bc_closed hδ0 hrep) x y : Bc (μ := μ) (δ := δ) l) : V) ∈ J
        rw [subMult_coe]; exact (hJ.1 y x hx).2
      · refine le_antisymm (fun x hx => ?_) (sup_le inf_le_left inf_le_left)
        have hx' : (x : V) ∈ J ⊓ G.part 0 ⊔ J ⊓ G.part 1 := hJ.2 ▸ hx
        obtain ⟨a, ⟨haJ, ha⟩, b, ⟨hbJ, hb⟩, hab⟩ := Submodule.mem_sup.1 hx'
        have e : x = ⟨a, hJB haJ⟩ + ⟨b, hJB hbJ⟩ := Subtype.ext (by simp [hab])
        rw [e]
        exact Submodule.add_mem_sup ⟨haJ, ha⟩ ⟨hbJ, hb⟩
    have hne' : J' ≠ ⊤ := by
      intro ht; apply hne
      refine le_antisymm hJB fun x hx => ?_
      have : (⟨x, hx⟩ : Bc (μ := μ) (δ := δ) l) ∈ J' := ht ▸ Submodule.mem_top
      exact this
    have hle := SK.prop_sI_B hJ' hne'
    intro x hx
    exact ⟨⟨x, hJB hx⟩, hle hx, rfl⟩
  · exact ⟨⟨x, hxB⟩, SK.odd_mem_I hx1, rfl⟩
  · obtain ⟨hD, hS, -⟩ := SK.prop_sI_C
    exact thm_A_alg hD hS

end clsthm

section reps

variable (h : IsDNovSuper δ G)

/-- every nonzero root lies in the class of a representative -/
theorem exists_rep (hδ0 : δ ≠ 0) {m : Module.Dual K (G.part 0)} (hm : m ∈ sroots h) (hm0 : m ≠ 0) :
    ∃ l ∈ sroots h, IsRep h l ∧ m ∈ clsC (δ := δ) l := by
  classical
  let T : Set ℕ := {k | (δ ^ k) • m ∈ sroots h}
  by_cases hfin : T.Finite
  · have hne : T.Nonempty := ⟨0, by simpa [T] using hm⟩
    let j := sSup T
    have hj : j ∈ T := Nat.sSup_mem hne hfin.bddAbove
    have hjmax : ∀ k ∈ T, j ≤ k → k = j := fun k hk hjk => le_antisymm (le_csSup hfin.bddAbove hk) hjk
    refine ⟨(δ ^ j) • m, hj, fun κ hκ ⟨k, hk⟩ => ?_, ⟨j, ?_⟩⟩
    · -- `k ≤ 0`
      have hk0 : k ≤ 0 := by
        by_contra hpos
        push Not at hpos
        have hmem : (k + j).toNat ∈ T := by
          show (δ ^ (k + j).toNat) • m ∈ sroots h
          rw [hk, smul_smul, ← zpow_natCast δ j, ← zpow_add₀ hδ0] at hκ
          rwa [← zpow_natCast, Int.toNat_of_nonneg (by omega)]
        have := hjmax _ hmem (by omega)
        omega
      refine ⟨(-k).toNat, ?_⟩
      show (δ⁻¹) ^ (-k).toNat • ((δ ^ j) • m) = κ
      rw [hk, inv_pow, ← zpow_natCast, ← zpow_neg, Int.toNat_of_nonneg (by omega), neg_neg]
    · show (δ⁻¹) ^ j • ((δ ^ j) • m) = m
      rw [smul_smul, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hδ0), one_smul]
  · -- `δ` is a root of unity
    have hmaps : Set.MapsTo (fun k : ℕ => (δ ^ k) • m) T (sroots h : Set (Module.Dual K (G.part 0))) :=
      fun k hk => hk
    obtain ⟨a, ha, b, hb, hab, heq⟩ := Set.Infinite.exists_ne_map_eq_of_mapsTo hfin hmaps
      (sroots h).finite_toSet
    have hpow : ∃ p : ℕ, 0 < p ∧ δ ^ p = 1 := by
      obtain ⟨v, hv⟩ : ∃ v, m v ≠ 0 := by by_contra hc; push Not at hc; exact hm0 (LinearMap.ext hc)
      have hv' := congrArg (fun f : Module.Dual K (G.part 0) => f v) heq
      simp only [LinearMap.smul_apply, smul_eq_mul] at hv'
      have hab' : δ ^ a = δ ^ b := mul_right_cancel₀ hv hv'
      rcases lt_or_gt_of_ne hab with h1 | h1
      · refine ⟨b - a, by omega, ?_⟩
        have : δ ^ a * δ ^ (b - a) = δ ^ a * 1 := by rw [← pow_add, Nat.add_sub_cancel' h1.le, mul_one, hab']
        exact mul_left_cancel₀ (pow_ne_zero _ hδ0) this
      · refine ⟨a - b, by omega, ?_⟩
        have : δ ^ b * δ ^ (a - b) = δ ^ b * 1 := by rw [← pow_add, Nat.add_sub_cancel' h1.le, mul_one, hab']
        exact mul_left_cancel₀ (pow_ne_zero _ hδ0) this
    obtain ⟨p, hp, hδp⟩ := hpow
    refine ⟨m, hm, fun κ _ ⟨k, hk⟩ => ⟨(p * k.natAbs - k).toNat, ?_⟩, ⟨0, by simp⟩⟩
    show (δ⁻¹) ^ (p * k.natAbs - k).toNat • m = κ
    rw [hk, inv_pow, ← zpow_natCast, ← zpow_neg,
      Int.toNat_of_nonneg (by have := Int.le_natAbs (a := k); nlinarith), neg_sub, zpow_sub₀ hδ0,
      zpow_mul, zpow_natCast δ p, hδp, one_zpow, div_one]

end reps

section radsup

variable (h : IsDNovSuper δ G)

/-- a graded ideal on whose even part all roots vanish -/
def RootNull (J : Submodule K V) : Prop :=
  IsGradedIdeal G J ∧ ∀ κ ∈ sroots h, ∀ x (hx : x ∈ J) (h0 : x ∈ G.part 0), κ ⟨x, h0⟩ = 0

lemma rootNull_closed {J : Submodule K V} (hJ : IsGradedIdeal G J) :
    ∀ x ∈ J, ∀ y ∈ J, μ x y ∈ J := fun x hx y _ => (hJ.1 y x hx).2

/-- a graded ideal is right nilpotent iff all roots vanish on its even part -/
theorem rightNil_iff_rootNull {J : Submodule K V} (hJ : IsGradedIdeal G J) :
    IsRightNil (subMult μ J (rootNull_closed hJ)) ↔ RootNull h J := by
  constructor
  · intro hn
    refine ⟨hJ, fun κ hκ x hx h0 => ?_⟩
    by_contra hne
    obtain ⟨w, -, hw0, -, hwe⟩ := lem_snil_eigvec h κ ((mem_sroots h).1 hκ)
    have hlx : lext G κ x ≠ 0 := by rw [show lext G κ x = κ ⟨x, h0⟩ from lext_even κ ⟨x, h0⟩]; exact hne
    have hwJ : w ∈ J := by
      have := J.smul_mem (lext G κ x)⁻¹ (hJ.1 w x hx).1
      rwa [hwe, smul_smul, inv_mul_cancel₀ hlx, one_smul] at this
    obtain ⟨k, hk⟩ := isNilpotent_R_of_rightNil hn ⟨x, hx⟩
    have hpow : ∀ m : ℕ, ((((R (subMult μ J (rootNull_closed hJ)) ⟨x, hx⟩) ^ m) ⟨w, hwJ⟩ : J) : V) =
        (lext G κ x) ^ m • w := by
      intro m
      induction m with
      | zero => simp
      | succ m ih => rw [pow_succ', Module.End.mul_apply, R_apply, subMult_coe, ih, map_smul,
          LinearMap.smul_apply, hwe, smul_smul, pow_succ]
    have := hpow k
    rw [hk] at this
    simp only [LinearMap.zero_apply, ZeroMemClass.coe_zero] at this
    exact hw0 ((smul_eq_zero.1 this.symm).resolve_left (pow_ne_zero _ hlx))
  · rintro ⟨-, hr⟩
    exact rnil_graded_sub h (rootNull_closed hJ) hJ.2 fun x hx h0 =>
      nil_of_roots_zero h h0 fun κ hκ => hr κ hκ x hx h0

/-- `Rad(𝔄)`: the sum of all graded ideals on which the roots vanish -/
def Rad : Submodule K V := ⨆ J : {J : Submodule K V // RootNull h J}, J.1

lemma le_Rad {J : Submodule K V} (hJ : RootNull h J) : J ≤ Rad h :=
  le_iSup (fun J : {J : Submodule K V // RootNull h J} => J.1) ⟨J, hJ⟩

lemma Rad_ideal : IsGradedIdeal G (Rad h) := by
  refine ⟨fun y x hx => ?_, ?_⟩
  · induction hx using Submodule.iSup_induction' with
    | mem J x hx => exact ⟨le_Rad h J.2 ((J.2.1.1 y x hx).1), le_Rad h J.2 ((J.2.1.1 y x hx).2)⟩
    | zero => simp
    | add a b _ _ ha hb =>
      simp only [map_add, LinearMap.add_apply]
      exact ⟨Submodule.add_mem _ ha.1 hb.1, Submodule.add_mem _ ha.2 hb.2⟩
  · refine le_antisymm (fun x hx => ?_) (sup_le inf_le_left inf_le_left)
    induction hx using Submodule.iSup_induction' with
    | mem J x hx =>
      have hx' : x ∈ J.1 ⊓ G.part 0 ⊔ J.1 ⊓ G.part 1 := J.2.1.2 ▸ hx
      obtain ⟨a, ⟨haJ, ha⟩, b, ⟨hbJ, hb⟩, rfl⟩ := Submodule.mem_sup.1 hx'
      exact Submodule.add_mem_sup ⟨le_Rad h J.2 haJ, ha⟩ ⟨le_Rad h J.2 hbJ, hb⟩
    | zero => exact Submodule.zero_mem _
    | add a b _ _ ha hb => exact Submodule.add_mem _ ha hb

lemma Rad_rootNull : RootNull h (Rad h) := by
  refine ⟨Rad_ideal h, fun κ hκ x hx h0 => ?_⟩
  -- even parts: every element of `Rad` is a sum of elements of `RootNull` ideals
  have key : ∀ v ∈ Rad h, ∃ a ∈ Rad h, a ∈ G.part 0 ∧ (∀ ha0 : a ∈ G.part 0, κ ⟨a, ha0⟩ = 0) ∧
      v - a ∈ G.part 1 := by
    intro v hv
    induction hv using Submodule.iSup_induction' with
    | mem J v hv =>
      have hv' : v ∈ J.1 ⊓ G.part 0 ⊔ J.1 ⊓ G.part 1 := J.2.1.2 ▸ hv
      obtain ⟨a, ⟨haJ, ha⟩, b, ⟨hbJ, hb⟩, rfl⟩ := Submodule.mem_sup.1 hv'
      exact ⟨a, le_Rad h J.2 haJ, ha, fun ha0 => J.2.2 κ hκ a haJ ha0, by simpa using hb⟩
    | zero => exact ⟨0, Submodule.zero_mem _, Submodule.zero_mem _, fun _ => map_zero _, by simp⟩
    | add v₁ v₂ _ _ h1 h2 =>
      obtain ⟨a1, ha1, ha10, hk1, hs1⟩ := h1
      obtain ⟨a2, ha2, ha20, hk2, hs2⟩ := h2
      refine ⟨a1 + a2, Submodule.add_mem _ ha1 ha2, Submodule.add_mem _ ha10 ha20, fun ha0 => ?_,
        by simpa [add_sub_add_comm] using Submodule.add_mem _ hs1 hs2⟩
      have := hk1 ha10; have := hk2 ha20
      have e : (⟨a1 + a2, ha0⟩ : G.part 0) = ⟨a1, ha10⟩ + ⟨a2, ha20⟩ := rfl
      rw [e, map_add, hk1 ha10, hk2 ha20, add_zero]
  obtain ⟨a, -, ha0, hka, hsub⟩ := key x hx
  have : x - a = 0 := G.mem_both (i := 0) (Submodule.sub_mem _ h0 ha0) (by simpa using hsub)
  have hxa : x = a := sub_eq_zero.1 this
  subst hxa
  exact hka h0

/-- `Rad(𝔄)` is the largest right nilpotent graded ideal (any `δ`) -/
theorem Rad_largest : IsGradedIdeal G (Rad h) ∧
    IsRightNil (subMult μ (Rad h) (rootNull_closed (Rad_ideal h))) ∧
    ∀ J : Submodule K V, ∀ hJ : IsGradedIdeal G J,
      IsRightNil (subMult μ J (rootNull_closed hJ)) → J ≤ Rad h :=
  ⟨Rad_ideal h, (rightNil_iff_rootNull h (Rad_ideal h)).2 (Rad_rootNull h),
    fun J hJ hn => le_Rad h ((rightNil_iff_rootNull h hJ).1 hn)⟩

end radsup

section radstruct

variable {h : IsDNovSuper δ G} {l : Module.Dual K (G.part 0)} (hδ0 : δ ≠ 0) (hrep : IsRep h l)
  (hl : prsD μ (G.part 0) l ≠ ⊥) (hl0 : l ≠ 0) (hδ1 : δ ≠ 1)

/-- `𝓘_λ` is a graded ideal of `𝔄` on which all roots vanish -/
theorem Icls_rootNull : RootNull h (Icls hδ0 hrep hl hl0 hδ1) := by
  set SK := classKey hδ0 hrep hl hl0 hδ1
  have hC1 := clsC_hC1 (h := h) (l := l) hδ0
  have hC2 := clsC_hC2 (h := h) hδ0 hrep
  have hsup := clsB_sup h (clsC (δ := δ) l)
  have hIid := SK.prop_sI_A.1
  -- ideal of `𝔄`
  have hideal : IsIdeal μ (Icls hδ0 hrep hl hl0 hδ1) := by
    rintro y _ ⟨x', hx', rfl⟩
    obtain ⟨yb, hyb, yc, hyc, rfl⟩ := Submodule.mem_sup.1
      (hsup ▸ Submodule.mem_top : y ∈ clsB (μ := μ) (clsC (δ := δ) l) ⊔ clsB (μ := μ) (clsC (δ := δ) l)ᶜ)
    have hz := clsB_mul_zero h _ hC1 hC2 x'.2 hyc
    have h1 := hIid.1 ⟨yb, hyb⟩ x' hx'
    simp only [Submodule.subtype_apply, map_add, LinearMap.add_apply, hz.1, hz.2, add_zero]
    exact ⟨⟨_, h1.1, rfl⟩, ⟨_, h1.2, rfl⟩⟩
  refine ⟨⟨hideal, ?_⟩, fun κ hκ x hx h0 => ?_⟩
  · refine le_antisymm (fun x hx => ?_) (sup_le inf_le_left inf_le_left)
    obtain ⟨x', hx', rfl⟩ := hx
    have hx'' : x' ∈ SK.I ⊓ (GB hδ0 hrep).part 0 ⊔ SK.I ⊓ (GB hδ0 hrep).part 1 := hIid.2 ▸ hx'
    obtain ⟨a, ⟨haI, ha⟩, b, ⟨hbI, hb⟩, rfl⟩ := Submodule.mem_sup.1 hx''
    simp only [map_add, Submodule.subtype_apply, Submodule.coe_add]
    exact Submodule.add_mem_sup ⟨⟨a, haI, rfl⟩, ha⟩ ⟨⟨b, hbI, rfl⟩, hb⟩
  · obtain ⟨x', hx', rfl⟩ := hx
    simp only [Submodule.subtype_apply] at h0 ⊢
    obtain ⟨w, hw, hw0, -, hwe⟩ := lem_snil_eigvec h κ ((mem_sroots h).1 hκ)
    by_cases hκC : κ ∈ clsC (δ := δ) l
    · obtain ⟨n, rfl⟩ := hκC
      have hlx : SK.lt x' = 0 := SK.lt_of_mem_I hx'
      have e1 : SK.lt x' = l ⟨(x' : V), h0⟩ := by
        show lext (GB hδ0 hrep) (lB hδ0 hrep) x' = _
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

end radstruct

section thmB

variable (h : IsDNovSuper δ G)

/-- for `δ ≠ 0`, `𝔄₀` is a right nilpotent graded ideal -/
theorem A0_rootNull (hδ0 : δ ≠ 0) : RootNull h (prsD μ (G.part 0) 0) := by
  have hid : IsGradedIdeal G (⨆ ν ∈ ({0} : Set (Module.Dual K (G.part 0))), prsD μ (G.part 0) ν) :=
    lem_sroot_ideal h {0} fun κ0 hκ0 _ κ hκ _ => by
      simp only [Set.mem_singleton_iff] at hκ0 hκ; subst hκ0
      intro e; apply hκ
      have := congrArg (fun f => δ⁻¹ • f) e
      simpa [smul_smul, inv_mul_cancel₀ hδ0] using this.symm
  have he : (⨆ ν ∈ ({0} : Set (Module.Dual K (G.part 0))), prsD μ (G.part 0) ν) = prsD μ (G.part 0) 0 := by
    simp
  rw [he] at hid
  refine ⟨hid, fun κ hκ x hx h0 => ?_⟩
  by_cases hκ0 : κ = 0
  · subst hκ0; rfl
  obtain ⟨w, hw, hw0, -, hwe⟩ := lem_snil_eigvec h κ ((mem_sroots h).1 hκ)
  have h1 : μ w x ∈ prsD μ (G.part 0) 0 := (hid.1 w x hx).1
  have h2 : μ w x ∈ prsD μ (G.part 0) κ := prs_invariant (pcomm_even h) κ x hw
  have hz : μ w x = 0 := by
    have := (prs_decomp (pcomm_even h)).2.1.pairwiseDisjoint (Ne.symm hκ0)
    exact Submodule.disjoint_def.1 this _ h1 h2
  rw [hwe] at hz
  have := (smul_eq_zero.1 hz).resolve_right hw0
  rwa [show lext G κ x = κ ⟨x, h0⟩ from lext_even κ ⟨x, h0⟩] at this

/-- **Theorem B** (B), `δ ∉ {0,1}`: `Rad(𝔄)` contains `𝔄₀` (the zero root subspace), all `𝓘_λ` and the odd
part `𝔄₁` -/
theorem thm_B_odd (hδ0 : δ ≠ 0) (hδ1 : δ ≠ 1) : G.part 1 ≤ Rad h := by
  intro x hx
  rw [sum_piS h x]
  refine Submodule.sum_mem _ fun κ hκ => ?_
  have hpx : piS h κ x ∈ G.part 1 := piS_part h κ hx
  by_cases hκ0 : κ = 0
  · subst hκ0; exact le_Rad h (A0_rootNull h hδ0) (piS_mem h 0 x)
  · obtain ⟨l, hlr, hrep, hκl⟩ := exists_rep h hδ0 hκ hκ0
    have hl0 : l ≠ 0 := by
      rintro rfl; obtain ⟨n, rfl⟩ := hκl; exact hκ0 (by simp)
    have hlb : prsD μ (G.part 0) l ≠ ⊥ := (mem_sroots h).1 hlr
    have hB : piS h κ x ∈ Bc (μ := μ) (δ := δ) l := le_biSup (prsD μ (G.part 0)) hκl (piS_mem h κ x)
    have := (thm_B_class hδ0 hrep hlb hl0 hδ1).2.1 ⟨hB, hpx⟩
    exact le_Rad h (Icls_rootNull hδ0 hrep hlb hl0 hδ1) this

end thmB

section proj

open Classical

variable (h : IsDNovSuper δ G) (C : Set (Module.Dual K (G.part 0)))

/-- the projection `𝔄 → 𝔅_C` along `𝔅_{Cᶜ}` -/
noncomputable def pC : V →ₗ[K] V :=
  ∑ κ ∈ (sroots h).filter (· ∈ C), piS h κ

lemma pC_apply (x : V) : pC h C x = ∑ κ ∈ (sroots h).filter (· ∈ C), piS h κ x := by
  simp [pC, LinearMap.sum_apply]

lemma pC_mem (x : V) : pC h C x ∈ clsB (μ := μ) C := by
  rw [pC_apply]
  refine Submodule.sum_mem _ fun κ hκ => ?_
  exact le_biSup (prsD μ (G.part 0)) (Finset.mem_filter.1 hκ).2 (piS_mem h κ x)

lemma pC_of_mem {v : V} (hv : v ∈ clsB (μ := μ) C) : pC h C v = v := by
  classical
  rw [pC_apply]
  conv_rhs => rw [sum_piS h v]
  refine Finset.sum_subset (Finset.filter_subset _ _) fun κ hκ hn => ?_
  have : κ ∉ C := fun hc => hn (Finset.mem_filter.2 ⟨hκ, hc⟩)
  exact piS_sup_zero h C this hv

lemma pC_of_memc {v : V} (hv : v ∈ clsB (μ := μ) Cᶜ) : pC h C v = 0 := by
  rw [pC_apply]
  exact Finset.sum_eq_zero fun κ hκ =>
    piS_sup_zero h Cᶜ (by simpa using (Finset.mem_filter.1 hκ).2) hv

lemma sub_pC_mem (x : V) : x - pC h C x ∈ clsB (μ := μ) Cᶜ := by
  classical
  have : x - pC h C x = ∑ κ ∈ (sroots h).filter (· ∉ C), piS h κ x := by
    rw [pC_apply, sub_eq_iff_eq_add]
    conv_lhs => rw [sum_piS h x, ← Finset.sum_filter_add_sum_filter_not (sroots h) (· ∈ C)]
    rw [add_comm]
  rw [this]
  refine Submodule.sum_mem _ fun κ hκ => ?_
  exact le_biSup (prsD μ (G.part 0)) (show κ ∈ Cᶜ from (Finset.mem_filter.1 hκ).2) (piS_mem h κ x)

variable (hC1 : ∀ κ0 ∈ C, κ0 ∈ sroots h → ∀ κ, κ ∉ C → κ ∈ sroots h → κ0 ≠ δ • κ)
  (hC2 : ∀ κ0, κ0 ∉ C → κ0 ∈ sroots h → ∀ κ ∈ C, κ ∈ sroots h → κ0 ≠ δ • κ)

include hC1 hC2 in
/-- the projection onto a class ideal is multiplicative -/
lemma pC_mul (x y : V) : pC h C (μ x y) = μ (pC h C x) (pC h C y) := by
  have hBc := (clsBc_ideal h C hC2).1
  have e : μ x y = μ (x - pC h C x) y + μ (pC h C x) (y - pC h C y) + μ (pC h C x) (pC h C y) := by
    simp only [map_sub, LinearMap.sub_apply]; abel
  rw [e, map_add, map_add, pC_of_memc h C ((hBc y _ (sub_pC_mem h C x)).2),
    (clsB_mul_zero h C hC1 hC2 (pC_mem h C x) (sub_pC_mem h C y)).1, map_zero, zero_add, zero_add,
    pC_of_mem h C ((clsB_ideal h C hC1).1 _ _ (pC_mem h C y)).1]

end proj

section kernel

variable (h : IsDNovSuper δ G)

omit [IsAlgClosed K] [CharZero K] in
lemma comp_mem {J : Submodule K V} (hJ : J = J ⊓ G.part 0 ⊔ J ⊓ G.part 1) {x x0 x1 : V} (hx : x ∈ J)
    (h0 : x0 ∈ G.part 0) (h1 : x1 ∈ G.part 1) (hs : x0 + x1 = x) : x0 ∈ J ∧ x1 ∈ J := by
  obtain ⟨a, ⟨haJ, ha⟩, b, ⟨hbJ, hb⟩, hab⟩ := Submodule.mem_sup.1 (hJ ▸ hx : x ∈ J ⊓ G.part 0 ⊔ J ⊓ G.part 1)
  have e : a - x0 = x1 - b := by rw [sub_eq_sub_iff_add_eq_add, hab, add_comm, hs]
  have hz : a - x0 = 0 := G.mem_both (i := 0) (Submodule.sub_mem _ ha h0) (by rw [e]; simpa using Submodule.sub_mem _ h1 hb)
  have ha' : a = x0 := sub_eq_zero.1 hz
  have hb' : b = x1 := by
    have : x1 - b = 0 := by rw [← e, hz]
    exact (sub_eq_zero.1 this).symm
  exact ⟨ha' ▸ haJ, hb' ▸ hbJ⟩

omit [IsAlgClosed K] [CharZero K] in
lemma graded_inf {J J' : Submodule K V} (hJ : J = J ⊓ G.part 0 ⊔ J ⊓ G.part 1)
    (hJ' : J' = J' ⊓ G.part 0 ⊔ J' ⊓ G.part 1) :
    J ⊓ J' = (J ⊓ J') ⊓ G.part 0 ⊔ (J ⊓ J') ⊓ G.part 1 := by
  refine le_antisymm (fun x ⟨hx, hx'⟩ => ?_) (sup_le inf_le_left inf_le_left)
  obtain ⟨x0, h0, x1, h1, hs⟩ := G.exists_decomp x
  obtain ⟨a0, a1⟩ := comp_mem hJ hx h0 h1 hs
  obtain ⟨b0, b1⟩ := comp_mem hJ' hx' h0 h1 hs
  rw [← hs]
  exact Submodule.add_mem_sup ⟨⟨a0, b0⟩, h0⟩ ⟨⟨a1, b1⟩, h1⟩

variable {l : Module.Dual K (G.part 0)} (hδ0 : δ ≠ 0) (hrep : IsRep h l)
  (hl : prsD μ (G.part 0) l ≠ ⊥) (hl0 : l ≠ 0) (hδ1 : δ ≠ 1)

include hδ0 hrep hl hl0 hδ1 in
/-- `Rad(𝔄) ∩ 𝔅_λ = 𝓘_λ` -/
lemma Rad_inf_Bc : Rad h ⊓ Bc (μ := μ) (δ := δ) l ≤ Icls hδ0 hrep hl hl0 hδ1 := by
  have hgr := graded_inf (Rad_ideal h).2 (Bc_ideal (h := h) hδ0 hrep).2
  have hid : IsGradedIdeal G (Rad h ⊓ Bc (μ := μ) (δ := δ) l) :=
    ⟨fun y x hx => ⟨⟨((Rad_ideal h).1 y x hx.1).1, ((Bc_ideal (h := h) hδ0 hrep).1 y x hx.2).1⟩,
      ⟨((Rad_ideal h).1 y x hx.1).2, ((Bc_ideal (h := h) hδ0 hrep).1 y x hx.2).2⟩⟩, hgr⟩
  refine (thm_B_class hδ0 hrep hl hl0 hδ1).1 _ hid inf_le_right fun he => ?_
  -- otherwise `λ` vanishes on `𝔅₀`
  apply lB_ne hδ0 hrep hl hl0
  ext y
  have hyR : ((y : Bc (μ := μ) (δ := δ) l) : V) ∈ Rad h := by
    have : ((y : Bc (μ := μ) (δ := δ) l) : V) ∈ Rad h ⊓ Bc (μ := μ) (δ := δ) l := by
      rw [he]; exact (y : Bc (μ := μ) (δ := δ) l).2
    exact this.1
  have := (Rad_rootNull h).2 l ((mem_sroots h).2 hl) _ hyR y.2
  simpa [lB, ι0] using this

include hδ0 hδ1 in
/-- **Theorem B** (B), kernel description (`δ ∉ {0,1}`): `x ∈ Rad(𝔄)` iff the component of `x` in every
class ideal `𝔅_λ` lies in `𝓘_λ` -/
theorem Rad_iff (x : V) : x ∈ Rad h ↔ ∀ (l : Module.Dual K (G.part 0)) (hrep : IsRep h l)
    (hl : prsD μ (G.part 0) l ≠ ⊥) (hl0 : l ≠ 0),
    pC h (clsC (δ := δ) l) x ∈ Icls hδ0 hrep hl hl0 hδ1 := by
  constructor
  · intro hx l hrep hl hl0
    refine Rad_inf_Bc h hδ0 hrep hl hl0 hδ1 ⟨?_, pC_mem h _ x⟩
    rw [pC_apply]
    exact Submodule.sum_mem _ fun κ _ => ideal_piS h (Rad_ideal h).1 κ hx
  · intro hall
    rw [sum_piS h x]
    refine Submodule.sum_mem _ fun κ hκ => ?_
    by_cases hκ0 : κ = 0
    · subst hκ0; exact le_Rad h (A0_rootNull h hδ0) (piS_mem h 0 x)
    obtain ⟨l, hlr, hrep, hκl⟩ := exists_rep h hδ0 hκ hκ0
    have hl0 : l ≠ 0 := by rintro rfl; obtain ⟨n, rfl⟩ := hκl; exact hκ0 (by simp)
    have hlb := (mem_sroots h).1 hlr
    have hI := hall l hrep hlb hl0
    have hπ : piS h κ (pC h (clsC (δ := δ) l) x) = piS h κ x := by
      have := sub_pC_mem h (clsC (δ := δ) l) x
      have h2 := piS_sup_zero h (clsC (δ := δ) l)ᶜ (show κ ∉ (clsC (δ := δ) l)ᶜ by simpa using hκl) this
      rw [map_sub, sub_eq_zero] at h2; exact h2.symm
    rw [← hπ]
    exact le_Rad h (Icls_rootNull hδ0 hrep hlb hl0 hδ1)
      (ideal_piS h (Icls_rootNull hδ0 hrep hlb hl0 hδ1).1.1 κ hI)

end kernel

end DNov
