import DNov.Examples

/-!
# §4: Remark `rem:solv` — for `δ ∉ {0,1}`, solvable graded ideals lie in the radical
-/

set_option linter.unusedSectionVars false

namespace DNov

open Module

section generic

variable {K V Q : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup Q] [Module K Q]

/-- if a subspace `S` maps multiplicatively onto an algebra containing a nonzero idempotent,
then `S` is not solvable -/
lemma not_solvable_of_idem {μ : Mult K V} {ν : Mult K Q} (S : Submodule K V)
    (hcl : ∀ a ∈ S, ∀ b ∈ S, μ a b ∈ S) (q : V →ₗ[K] Q)
    (hq : ∀ a ∈ S, ∀ b ∈ S, q (μ a b) = ν (q a) (q b)) {e : Q} (he : ν e e = e) (he0 : e ≠ 0)
    (hS : ∃ d ∈ S, q d = e) : ¬ IsSolvableI μ S := by
  rintro ⟨n, hn⟩
  have key : ∀ m, ∃ d ∈ dser μ S m, d ∈ S ∧ q d = e := by
    intro m
    induction m with
    | zero => obtain ⟨d, hd, hqd⟩ := hS; exact ⟨d, hd, hd, hqd⟩
    | succ m ih =>
      obtain ⟨d, hd, hdS, hqd⟩ := ih
      exact ⟨μ d d, mul_mem_prodSp hd hd, hcl d hdS d hdS, by rw [hq d hdS d hdS, hqd, he]⟩
  obtain ⟨d, hd, -, hqd⟩ := key n
  rw [hn, Submodule.mem_bot] at hd
  exact he0 (by rw [← hqd, hd, map_zero])

end generic

section main

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [IsAlgClosed K]
  [FiniteDimensional K V] [CharZero K] {δ : K} {μ : Mult K V} {G : Grading μ}

/-- a class ideal whose quotient by `𝓘_λ` has a nonzero idempotent is not solvable -/
lemma Bc_not_solvable {h : IsDNovSuper δ G} {l : Module.Dual K (G.part 0)} (hδ0 : δ ≠ 0)
    (hrep : IsRep h l) (I : Submodule K (Bc (μ := μ) (δ := δ) l))
    (hI : IsIdeal (subMult μ _ (Bc_closed (h := h) hδ0 hrep)) I)
    {Q : Type*} [AddCommGroup Q] [Module K Q] {ν : Mult K Q}
    (Φ : MIso (quotMult _ I hI) ν) {e : Q} (he : ν e e = e) (he0 : e ≠ 0) :
    ¬ IsSolvableI μ (Bc (μ := μ) (δ := δ) l) := by
  classical
  set C := clsC (δ := δ) l
  have hC1 := clsC_hC1 (h := h) (l := l) hδ0
  have hC2 := clsC_hC2 (h := h) hδ0 hrep
  let q : V →ₗ[K] Q := Φ.e.toLinearMap ∘ₗ I.mkQ ∘ₗ
    (pC h C).codRestrict (Bc (μ := μ) (δ := δ) l) (pC_mem h C)
  have hq1 : ∀ a (ha : a ∈ Bc (μ := μ) (δ := δ) l), q a = Φ.e (Submodule.Quotient.mk ⟨a, ha⟩) := by
    intro a ha
    simp only [q, LinearMap.comp_apply, LinearEquiv.coe_coe, Submodule.mkQ_apply]
    congr 2; exact Subtype.ext (pC_of_mem h C ha)
  refine not_solvable_of_idem _ (Bc_closed (h := h) hδ0 hrep) q (fun a ha b hb => ?_) he he0 ?_
  · rw [hq1 a ha, hq1 b hb, hq1 _ (Bc_closed (h := h) hδ0 hrep a ha b hb), ← Φ.map_mul, quotMult_mk]
    rfl
  · obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective I (Φ.e.symm e)
    refine ⟨y, y.2, ?_⟩
    rw [hq1 y y.2, hy, LinearEquiv.apply_symm_apply]

/-- **Remark `rem:solv`** (`δ ∉ {0,1}`): every solvable graded ideal lies in `Rad(𝔄)`; hence
`Rad(𝔄)` is the largest solvable graded ideal, and solvable ⇔ right nilpotent -/
theorem solvable_le_Rad (h : IsDNovSuper δ G) (hδ0 : δ ≠ 0) (hδ1 : δ ≠ 1) {J : Submodule K V}
    (hJ : IsGradedIdeal G J) (hs : IsSolvableI μ J) : J ≤ Rad h := by
  classical
  intro x hx
  rw [Rad_iff h hδ0 hδ1]
  intro l hrep hl hl0
  set C := clsC (δ := δ) l
  have hC1 := clsC_hC1 (h := h) (l := l) hδ0
  have hC2 := clsC_hC2 (h := h) hδ0 hrep
  set J' := J.map (pC h C)
  have hmulL : ∀ y u, μ y (pC h C u) = pC h C (μ y u) := by
    intro y u
    rw [pC_mul h C hC1 hC2]
    have e : μ y (pC h C u) = μ (pC h C y) (pC h C u) + μ (y - pC h C y) (pC h C u) := by
      simp only [map_sub, LinearMap.sub_apply]; abel
    rw [e, (clsB_mul_zero h C hC1 hC2 (pC_mem h C u) (sub_pC_mem h C y)).2, add_zero]
  have hmulR : ∀ y u, μ (pC h C u) y = pC h C (μ u y) := by
    intro y u
    rw [pC_mul h C hC1 hC2]
    have e : μ (pC h C u) y = μ (pC h C u) (pC h C y) + μ (pC h C u) (y - pC h C y) := by
      simp only [map_sub]; abel
    rw [e, (clsB_mul_zero h C hC1 hC2 (pC_mem h C u) (sub_pC_mem h C y)).1, add_zero]
  have hpart : ∀ {i : ZMod 2} {u : V}, u ∈ G.part i → pC h C u ∈ G.part i := by
    intro i u hu
    rw [pC_apply]
    exact Submodule.sum_mem _ fun κ _ => piS_part h κ hu
  have hJ' : IsGradedIdeal G J' := by
    refine ⟨?_, ?_⟩
    · rintro y _ ⟨u, hu, rfl⟩
      exact ⟨by rw [hmulL]; exact ⟨_, (hJ.1 y u hu).1, rfl⟩,
        by rw [hmulR]; exact ⟨_, (hJ.1 y u hu).2, rfl⟩⟩
    · refine le_antisymm (fun z hz => ?_) (sup_le inf_le_left inf_le_left)
      obtain ⟨u, hu, rfl⟩ := hz
      obtain ⟨u0, h0, u1, h1, rfl⟩ := G.exists_decomp u
      obtain ⟨c0, c1⟩ := comp_mem' hJ.2 hu h0 h1 rfl
      rw [map_add]
      exact Submodule.add_mem_sup ⟨⟨u0, c0, rfl⟩, hpart h0⟩ ⟨⟨u1, c1, rfl⟩, hpart h1⟩
  have hJ'B : J' ≤ Bc (μ := μ) (δ := δ) l := by
    rintro _ ⟨u, -, rfl⟩; exact pC_mem h C u
  by_cases hJB : J' = Bc (μ := μ) (δ := δ) l
  · exfalso
    -- `𝔅_λ` would be solvable
    have hd : ∀ n, dser μ (Bc (μ := μ) (δ := δ) l) n ≤ (dser μ J n).map (pC h C) := by
      intro n
      induction n with
      | zero => exact hJB.ge
      | succ n ih =>
        refine le_trans (prodSp_mono ih ih) (prodSp_le fun a ha b hb => ?_)
        obtain ⟨a', ha', rfl⟩ := ha
        obtain ⟨b', hb', rfl⟩ := hb
        rw [← pC_mul h C hC1 hC2]
        exact ⟨_, mul_mem_prodSp ha' hb', rfl⟩
    have hBs : IsSolvableI μ (Bc (μ := μ) (δ := δ) l) := by
      obtain ⟨n, hn⟩ := hs
      exact ⟨n, eq_bot_iff.2 (le_trans (hd n) (by rw [hn, Submodule.map_bot]))⟩
    rcases (thm_B_class hδ0 hrep hl hl0 hδ1).2.2 with hΦ | ⟨-, hΦ⟩
    · obtain ⟨Φ⟩ := hΦ
      exact Bc_not_solvable hδ0 hrep _ _ Φ (e := (1 : K)) (by simp) one_ne_zero hBs
    · obtain ⟨Φ⟩ := hΦ
      exact Bc_not_solvable hδ0 hrep _ _ Φ (e := ((1 : K), (0 : K))) (by simp)
        (by simp) hBs
  · exact (thm_B_class hδ0 hrep hl hl0 hδ1).1 J' hJ' hJ'B hJB ⟨x, hx, rfl⟩

/-- **Remark `rem:solv`** (`δ ∉ {0,1}`): semisimple ⇔ `Rad(𝔄) = 0` -/
theorem ss_iff_Rad (h : IsDNovSuper δ G) (hδ0 : δ ≠ 0) (hδ1 : δ ≠ 1) :
    IsSemisimpleS G ↔ Rad h = ⊥ :=
  ⟨Rad_eq_bot_of_ss h, fun hR I hI hs => eq_bot_iff.2 (hR ▸ solvable_le_Rad h hδ0 hδ1 hI hs)⟩

/-- **Remark `rem:solv`** (`δ ∉ {0,1}`): a solvable superalgebra coincides with its radical
(hence is right nilpotent) -/
theorem solvable_Rad_top (h : IsDNovSuper δ G) (hδ0 : δ ≠ 0) (hδ1 : δ ≠ 1)
    (hs : IsSolvableI μ ⊤) : Rad h = ⊤ :=
  eq_top_iff.2 (solvable_le_Rad h hδ0 hδ1
    ⟨fun _ _ _ => ⟨trivial, trivial⟩, by rw [top_inf_eq, top_inf_eq, G.compl.sup_eq_top]⟩ hs)

lemma dser_mono {I J : Submodule K V} (hIJ : I ≤ J) : ∀ n, dser μ I n ≤ dser μ J n
  | 0 => hIJ
  | n + 1 => prodSp_mono (dser_mono hIJ n) (dser_mono hIJ n)

/-- the radical is solvable -/
lemma Rad_solvable (h : IsDNovSuper δ G) : IsSolvableI μ (Rad h) := by
  refine solvable_of_rightNil (Rad_ideal h).1 ?_
  obtain ⟨n, hn⟩ := (rightNil_iff_rootNull h (Rad_ideal h)).2 (Rad_rootNull h)
  exact ⟨n, by rw [rpowI_eq_map (rootNull_closed (Rad_ideal h)), hn, Submodule.map_bot]⟩

/-- **Corollary `cor:min`** (`δ ∉ {0,1}`), first part: a minimal graded ideal `𝓘` with `𝓘² ≠ 0`
satisfies `𝓘² = 𝓘`, `𝓘 ∩ Rad(𝔄) = 0` and `𝓘 ⊆ 𝔄₀` -/
theorem cor_min_even (h : IsDNovSuper δ G) (hδ0 : δ ≠ 0) (hδ1 : δ ≠ 1) {I : Submodule K V}
    (hI : IsGradedIdeal G I) (hmin : ∀ J, IsGradedIdeal G J → J ≤ I → J = ⊥ ∨ J = I)
    (hsq : prodSp μ I I ≠ ⊥) :
    prodSp μ I I = I ∧ I ⊓ Rad h = ⊥ ∧ I ≤ G.part 0 := by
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
  refine ⟨hsqI, hR, fun x hx => ?_⟩
  obtain ⟨x0, h0, x1, h1, rfl⟩ := G.exists_decomp x
  obtain ⟨c0, c1⟩ := comp_mem' hI.2 hx h0 h1 rfl
  have : x1 ∈ I ⊓ Rad h := ⟨c1, thm_B_odd h hδ0 hδ1 h1⟩
  rw [hR, Submodule.mem_bot] at this
  rw [this, add_zero]; exact h0

section minIso

variable {h : IsDNovSuper δ G} {l : Module.Dual K (G.part 0)} (hδ0 : δ ≠ 0) (hrep : IsRep h l)

include hδ0 hrep in
lemma pC_mulL (y u : V) : μ y (pC h (clsC (δ := δ) l) u) = pC h (clsC (δ := δ) l) (μ y u) := by
  have hC1 := clsC_hC1 (h := h) (l := l) hδ0
  have hC2 := clsC_hC2 (h := h) hδ0 hrep
  rw [pC_mul h (clsC (δ := δ) l) hC1 hC2]
  have e : μ y (pC h (clsC (δ := δ) l) u) = μ (pC h (clsC (δ := δ) l) y) (pC h (clsC (δ := δ) l) u) +
      μ (y - pC h (clsC (δ := δ) l) y) (pC h (clsC (δ := δ) l) u) := by
    simp only [map_sub, LinearMap.sub_apply]; abel
  rw [e, (clsB_mul_zero h (clsC (δ := δ) l) hC1 hC2 (pC_mem h (clsC (δ := δ) l) u) (sub_pC_mem h (clsC (δ := δ) l) y)).2, add_zero]

include hδ0 hrep in
lemma pC_mulR (y u : V) : μ (pC h (clsC (δ := δ) l) u) y = pC h (clsC (δ := δ) l) (μ u y) := by
  have hC1 := clsC_hC1 (h := h) (l := l) hδ0
  have hC2 := clsC_hC2 (h := h) hδ0 hrep
  rw [pC_mul h (clsC (δ := δ) l) hC1 hC2]
  have e : μ (pC h (clsC (δ := δ) l) u) y = μ (pC h (clsC (δ := δ) l) u) (pC h (clsC (δ := δ) l) y) +
      μ (pC h (clsC (δ := δ) l) u) (y - pC h (clsC (δ := δ) l) y) := by
    simp only [map_sub]; abel
  rw [e, (clsB_mul_zero h (clsC (δ := δ) l) hC1 hC2 (pC_mem h (clsC (δ := δ) l) u) (sub_pC_mem h (clsC (δ := δ) l) y)).1, add_zero]

lemma pC_part {C : Set (Module.Dual K (G.part 0))} {i : ZMod 2} {u : V} (hu : u ∈ G.part i) :
    pC h C u ∈ G.part i := by
  classical
  rw [pC_apply]
  exact Submodule.sum_mem _ fun κ _ => piS_part h κ hu

/-- generic form of `cor:min`: a minimal graded ideal whose projection to `𝔅_λ` is not inside the
"maximal" graded ideal `𝓝` is isomorphic to `𝔅_λ/𝓝` -/
theorem min_iso_generic (hl : prsD μ (G.part 0) l ≠ ⊥) (N : Submodule K (Bc (μ := μ) (δ := δ) l))
    (hN : IsIdeal (subMult μ _ (Bc_closed (h := h) hδ0 hrep)) N)
    (hNg : IsGradedIdeal G (N.map (Bc (μ := μ) (δ := δ) l).subtype))
    (hmax : ∀ J, IsGradedIdeal G J → J ≤ Bc (μ := μ) (δ := δ) l → J ≠ Bc (μ := μ) (δ := δ) l →
      J ≤ N.map (Bc (μ := μ) (δ := δ) l).subtype)
    {I : Submodule K V} (hI : IsGradedIdeal G I)
    (hmin : ∀ J, IsGradedIdeal G J → J ≤ I → J = ⊥ ∨ J = I)
    (hnot : ¬ I.map (pC h (clsC (δ := δ) l)) ≤ N.map (Bc (μ := μ) (δ := δ) l).subtype) :
    Isom (subMult μ I fun x _ y hy => (hI.1 x y hy).1) (quotMult _ N hN) := by
  set NN := N.map (Bc (μ := μ) (δ := δ) l).subtype
  classical
  set C := clsC (δ := δ) l
  set p := pC h C
  have hC1 := clsC_hC1 (h := h) (l := l) hδ0
  have hC2 := clsC_hC2 (h := h) hδ0 hrep
  let B := Bc (μ := μ) (δ := δ) l
  have hIc := hNg
  -- `p(𝓘)` is a graded ideal, hence `= 𝔅`
  have hJ' : IsGradedIdeal G (I.map p) := by
    refine ⟨?_, ?_⟩
    · rintro y _ ⟨u, hu, rfl⟩
      exact ⟨by rw [pC_mulL hδ0 hrep]; exact ⟨_, (hI.1 y u hu).1, rfl⟩,
        by rw [pC_mulR hδ0 hrep]; exact ⟨_, (hI.1 y u hu).2, rfl⟩⟩
    · refine le_antisymm (fun z hz => ?_) (sup_le inf_le_left inf_le_left)
      obtain ⟨u, hu, rfl⟩ := hz
      obtain ⟨u0, h0, u1, h1, rfl⟩ := G.exists_decomp u
      obtain ⟨c0, c1⟩ := comp_mem' hI.2 hu h0 h1 rfl
      rw [map_add]
      exact Submodule.add_mem_sup ⟨⟨u0, c0, rfl⟩, pC_part h0⟩ ⟨⟨u1, c1, rfl⟩, pC_part h1⟩
  have hJB : I.map p = B := by
    by_contra hne
    exact hnot (hmax _ hJ' (by rintro _ ⟨u, -, rfl⟩; exact pC_mem h C u) hne)
  -- the kernel of `p|_𝓘` is zero
  have hker : ∀ x ∈ I, p x = 0 → x = 0 := by
    have hKg : IsGradedIdeal G (I ⊓ clsB (μ := μ) Cᶜ) :=
      ⟨fun y x hx => ⟨⟨(hI.1 y x hx.1).1, ((clsBc_ideal h C hC2).1 y x hx.2).1⟩,
        ⟨(hI.1 y x hx.1).2, ((clsBc_ideal h C hC2).1 y x hx.2).2⟩⟩,
        graded_inf hI.2 (clsBc_ideal h C hC2).2⟩
    rcases hmin _ hKg inf_le_left with e | e
    · intro x hx hpx
      have : x ∈ I ⊓ clsB (μ := μ) Cᶜ := ⟨hx, by
        have := sub_pC_mem h C x; rwa [show pC h C x = 0 from hpx, sub_zero] at this⟩
      rwa [e, Submodule.mem_bot] at this
    · exfalso
      apply hl
      rw [eq_bot_iff]
      intro v hv
      have hvB : v ∈ B := le_biSup (prsD μ (G.part 0)) (show l ∈ C from ⟨0, by simp⟩) hv
      rw [← hJB] at hvB
      obtain ⟨u, hu, rfl⟩ := hvB
      have : u ∈ I ⊓ clsB (μ := μ) Cᶜ := by rw [e]; exact hu
      rw [pC_of_memc h C this.2]; exact Submodule.zero_mem _
  -- `𝓘_λ = 0`
  have hIcb : NN = ⊥ := by
    have hPg : IsGradedIdeal G (I ⊓ (NN).comap p) := by
      refine ⟨fun y x hx => ⟨⟨(hI.1 y x hx.1).1, ?_⟩, ⟨(hI.1 y x hx.1).2, ?_⟩⟩, ?_⟩
      · rw [SetLike.mem_coe, Submodule.mem_comap, ← pC_mulL hδ0 hrep]; exact (hIc.1 y _ hx.2).1
      · rw [SetLike.mem_coe, Submodule.mem_comap, ← pC_mulR hδ0 hrep]; exact (hIc.1 y _ hx.2).2
      · refine le_antisymm (fun x hx => ?_) (sup_le inf_le_left inf_le_left)
        obtain ⟨x0, h0, x1, h1, rfl⟩ := G.exists_decomp x
        obtain ⟨c0, c1⟩ := comp_mem' hI.2 hx.1 h0 h1 rfl
        have hpx : p x0 + p x1 ∈ NN := by rw [← map_add]; exact hx.2
        obtain ⟨d0, d1⟩ := comp_mem' hIc.2 hpx (pC_part h0) (pC_part h1) rfl
        exact Submodule.add_mem_sup ⟨⟨c0, d0⟩, h0⟩ ⟨⟨c1, d1⟩, h1⟩
    rcases hmin _ hPg inf_le_left with e | e
    · rw [eq_bot_iff]
      intro v hv
      have hvB : v ∈ I.map p := by rw [hJB]; obtain ⟨w, -, rfl⟩ := hv; exact w.2
      obtain ⟨u, hu, rfl⟩ := hvB
      have : u ∈ I ⊓ (NN).comap p := ⟨hu, hv⟩
      rw [e, Submodule.mem_bot] at this
      rw [this, map_zero]; exact Submodule.zero_mem _
    · exfalso
      exact hnot (by
        rintro _ ⟨u, hu, rfl⟩
        have : u ∈ I ⊓ (NN).comap p := by rw [e]; exact hu
        exact this.2)
  have hSKb : N = ⊥ := by
    rw [eq_bot_iff]; intro u hu
    have : (u : V) ∈ NN := ⟨u, hu, rfl⟩
    rw [hIcb, Submodule.mem_bot] at this
    exact (Submodule.mem_bot _).2 (Subtype.ext this)
  -- `𝓘 ≅ 𝔅`
  let f : I →ₗ[K] B := (p.comp I.subtype).codRestrict B fun x => pC_mem h C x
  have hfinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro x hx
    have := hker x x.2 (congrArg Subtype.val (LinearMap.mem_ker.1 hx))
    exact (Submodule.mem_bot _).2 (Subtype.ext this)
  have hfsurj : Function.Surjective f := by
    intro b
    have : (b : V) ∈ I.map p := by rw [hJB]; exact b.2
    obtain ⟨u, hu, hub⟩ := this
    exact ⟨⟨u, hu⟩, Subtype.ext hub⟩
  have Φ1 : Isom (subMult μ I fun x _ y hy => (hI.1 x y hy).1)
      (subMult μ B (Bc_closed (h := h) hδ0 hrep)) :=
    ⟨⟨LinearEquiv.ofBijective f ⟨hfinj, hfsurj⟩, fun x y => Subtype.ext (by
      simp only [f, LinearMap.comp_apply,
        Submodule.subtype_apply, subMult_coe]
      exact pC_mul h C hC1 hC2 _ _)⟩⟩
  have Φ2 := isom_quot_bot hN hSKb
  exact Φ1.trans' Φ2

variable (hl : prsD μ (G.part 0) l ≠ ⊥) (hl0 : l ≠ 0) (hδ1 : δ ≠ 1)

/-- **Corollary `cor:min`** (`δ ∉ {0,1}`), isomorphism part: a minimal graded ideal `𝓘` with
`𝓘² ≠ 0` whose component in the class ideal `𝔅_λ` is not contained in `𝓘_λ` is `≅ ℂ` or
(`δ = −1`) `≅ 𝐒₂` -/
theorem cor_min_iso_cls {I : Submodule K V} (hI : IsGradedIdeal G I)
    (hmin : ∀ J, IsGradedIdeal G J → J ≤ I → J = ⊥ ∨ J = I)
    (hnot : ¬ I.map (pC h (clsC (δ := δ) l)) ≤ Icls hδ0 hrep hl hl0 hδ1) :
    Isom (subMult μ I fun x _ y hy => (hI.1 x y hy).1) (mulK K) ∨
      (δ = -1 ∧ Isom (subMult μ I fun x _ y hy => (hI.1 x y hy).1) (S2 (K := K))) := by
  classical
  set C := clsC (δ := δ) l
  set p := pC h C
  have hC1 := clsC_hC1 (h := h) (l := l) hδ0
  have hC2 := clsC_hC2 (h := h) hδ0 hrep
  set B := Bc (μ := μ) (δ := δ) l
  set SK := classKey hδ0 hrep hl hl0 hδ1
  have hIc := (Icls_rootNull hδ0 hrep hl hl0 hδ1).1
  -- `p(𝓘)` is a graded ideal, hence `= 𝔅`
  have hJ' : IsGradedIdeal G (I.map p) := by
    refine ⟨?_, ?_⟩
    · rintro y _ ⟨u, hu, rfl⟩
      exact ⟨by rw [pC_mulL hδ0 hrep]; exact ⟨_, (hI.1 y u hu).1, rfl⟩,
        by rw [pC_mulR hδ0 hrep]; exact ⟨_, (hI.1 y u hu).2, rfl⟩⟩
    · refine le_antisymm (fun z hz => ?_) (sup_le inf_le_left inf_le_left)
      obtain ⟨u, hu, rfl⟩ := hz
      obtain ⟨u0, h0, u1, h1, rfl⟩ := G.exists_decomp u
      obtain ⟨c0, c1⟩ := comp_mem' hI.2 hu h0 h1 rfl
      rw [map_add]
      exact Submodule.add_mem_sup ⟨⟨u0, c0, rfl⟩, pC_part h0⟩ ⟨⟨u1, c1, rfl⟩, pC_part h1⟩
  have hJB : I.map p = B := by
    by_contra hne
    exact hnot ((thm_B_class hδ0 hrep hl hl0 hδ1).1 _ hJ' (by rintro _ ⟨u, -, rfl⟩; exact pC_mem h C u) hne)
  -- the kernel of `p|_𝓘` is zero
  have hker : ∀ x ∈ I, p x = 0 → x = 0 := by
    have hKg : IsGradedIdeal G (I ⊓ clsB (μ := μ) Cᶜ) :=
      ⟨fun y x hx => ⟨⟨(hI.1 y x hx.1).1, ((clsBc_ideal h C hC2).1 y x hx.2).1⟩,
        ⟨(hI.1 y x hx.1).2, ((clsBc_ideal h C hC2).1 y x hx.2).2⟩⟩,
        graded_inf hI.2 (clsBc_ideal h C hC2).2⟩
    rcases hmin _ hKg inf_le_left with e | e
    · intro x hx hpx
      have : x ∈ I ⊓ clsB (μ := μ) Cᶜ := ⟨hx, by
        have := sub_pC_mem h C x; rwa [show pC h C x = 0 from hpx, sub_zero] at this⟩
      rwa [e, Submodule.mem_bot] at this
    · exfalso
      apply hl
      rw [eq_bot_iff]
      intro v hv
      have hvB : v ∈ B := le_biSup (prsD μ (G.part 0)) (show l ∈ C from ⟨0, by simp⟩) hv
      rw [← hJB] at hvB
      obtain ⟨u, hu, rfl⟩ := hvB
      have : u ∈ I ⊓ clsB (μ := μ) Cᶜ := by rw [e]; exact hu
      rw [pC_of_memc h C this.2]; exact Submodule.zero_mem _
  -- `𝓘_λ = 0`
  have hIcb : Icls hδ0 hrep hl hl0 hδ1 = ⊥ := by
    have hPg : IsGradedIdeal G (I ⊓ (Icls hδ0 hrep hl hl0 hδ1).comap p) := by
      refine ⟨fun y x hx => ⟨⟨(hI.1 y x hx.1).1, ?_⟩, ⟨(hI.1 y x hx.1).2, ?_⟩⟩, ?_⟩
      · rw [SetLike.mem_coe, Submodule.mem_comap, ← pC_mulL hδ0 hrep]; exact (hIc.1 y _ hx.2).1
      · rw [SetLike.mem_coe, Submodule.mem_comap, ← pC_mulR hδ0 hrep]; exact (hIc.1 y _ hx.2).2
      · refine le_antisymm (fun x hx => ?_) (sup_le inf_le_left inf_le_left)
        obtain ⟨x0, h0, x1, h1, rfl⟩ := G.exists_decomp x
        obtain ⟨c0, c1⟩ := comp_mem' hI.2 hx.1 h0 h1 rfl
        have hpx : p x0 + p x1 ∈ Icls hδ0 hrep hl hl0 hδ1 := by rw [← map_add]; exact hx.2
        obtain ⟨d0, d1⟩ := comp_mem' hIc.2 hpx (pC_part h0) (pC_part h1) rfl
        exact Submodule.add_mem_sup ⟨⟨c0, d0⟩, h0⟩ ⟨⟨c1, d1⟩, h1⟩
    rcases hmin _ hPg inf_le_left with e | e
    · rw [eq_bot_iff]
      intro v hv
      have hvB : v ∈ I.map p := by rw [hJB]; obtain ⟨w, -, rfl⟩ := hv; exact w.2
      obtain ⟨u, hu, rfl⟩ := hvB
      have : u ∈ I ⊓ (Icls hδ0 hrep hl hl0 hδ1).comap p := ⟨hu, hv⟩
      rw [e, Submodule.mem_bot] at this
      rw [this, map_zero]; exact Submodule.zero_mem _
    · exfalso
      exact hnot (by
        rintro _ ⟨u, hu, rfl⟩
        have : u ∈ I ⊓ (Icls hδ0 hrep hl hl0 hδ1).comap p := by rw [e]; exact hu
        exact this.2)
  have hSKb : SK.I = ⊥ := by
    rw [eq_bot_iff]; intro u hu
    have : (u : V) ∈ Icls hδ0 hrep hl hl0 hδ1 := ⟨u, hu, rfl⟩
    rw [hIcb, Submodule.mem_bot] at this
    exact (Submodule.mem_bot _).2 (Subtype.ext this)
  -- `𝓘 ≅ 𝔅`
  let f : I →ₗ[K] B := (p.comp I.subtype).codRestrict B fun x => pC_mem h C x
  have hfinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro x hx
    have := hker x x.2 (congrArg Subtype.val (LinearMap.mem_ker.1 hx))
    exact (Submodule.mem_bot _).2 (Subtype.ext this)
  have hfsurj : Function.Surjective f := by
    intro b
    have : (b : V) ∈ I.map p := by rw [hJB]; exact b.2
    obtain ⟨u, hu, hub⟩ := this
    exact ⟨⟨u, hu⟩, Subtype.ext hub⟩
  have Φ1 : Isom (subMult μ I fun x _ y hy => (hI.1 x y hy).1)
      (subMult μ B (Bc_closed (h := h) hδ0 hrep)) :=
    ⟨⟨LinearEquiv.ofBijective f ⟨hfinj, hfsurj⟩, fun x y => Subtype.ext (by
      simp only [LinearEquiv.ofBijective_apply, f, LinearMap.codRestrict_apply, LinearMap.comp_apply,
        Submodule.subtype_apply, subMult_coe]
      exact pC_mul h C hC1 hC2 _ _)⟩⟩
  have Φ2 := isom_quot_bot SK.I_ideal hSKb
  rcases (thm_B_class hδ0 hrep hl hl0 hδ1).2.2 with hq | ⟨hm, hq⟩
  · exact Or.inl ((Φ1.trans' Φ2).trans' hq)
  · exact Or.inr ⟨hm, (Φ1.trans' Φ2).trans' hq⟩

end minIso

/-- **Corollary `cor:min`** (`δ ∉ {0,1}`): a minimal graded ideal `𝓘` with `𝓘² ≠ 0` lies in `𝔄₀`
and is `≅ ℂ` or (`δ = −1`) `≅ 𝐒₂` -/
theorem cor_min (h : IsDNovSuper δ G) (hδ0 : δ ≠ 0) (hδ1 : δ ≠ 1) {I : Submodule K V}
    (hI : IsGradedIdeal G I) (hmin : ∀ J, IsGradedIdeal G J → J ≤ I → J = ⊥ ∨ J = I)
    (hsq : prodSp μ I I ≠ ⊥) :
    I ≤ G.part 0 ∧ (Isom (subMult μ I fun x _ y hy => (hI.1 x y hy).1) (mulK K) ∨
      (δ = -1 ∧ Isom (subMult μ I fun x _ y hy => (hI.1 x y hy).1) (S2 (K := K)))) := by
  obtain ⟨hsqI, hR, hev⟩ := cor_min_even h hδ0 hδ1 hI hmin hsq
  refine ⟨hev, ?_⟩
  have hI0 : I ≠ ⊥ := fun e => hsq (by rw [e]; exact eq_bot_iff.2 (prodSp_le fun a ha _ _ => by
    rw [Submodule.mem_bot] at ha; simp [ha]))
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI0
  have hxR : x ∉ Rad h := fun hr => hx0 (by
    have : x ∈ I ⊓ Rad h := ⟨hx, hr⟩
    rwa [hR, Submodule.mem_bot] at this)
  rw [Rad_iff h hδ0 hδ1] at hxR
  push Not at hxR
  obtain ⟨l, hrep, hl, hl0, hnot⟩ := hxR
  exact cor_min_iso_cls hδ0 hrep hl hl0 hδ1 hI hmin fun hle => hnot (hle ⟨x, hx, rfl⟩)

end main

end DNov
