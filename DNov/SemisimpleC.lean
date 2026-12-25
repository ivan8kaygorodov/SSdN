import DNov.Copies

/-!
# §4: Lemma `lem:ss` (C): a direct sum of simple superalgebras is semisimple
-/

set_option linter.unusedSectionVars false

namespace DNov

open Module

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {μ : Mult K V} {G : Grading μ}
  {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Submodule K V}
  (hi : iSupIndep S) (hs : iSup S = ⊤)

lemma sum_proj_univ (x : V) : x = ∑ k, proj hi hs k x := by
  classical
  conv_lhs => rw [sum_proj hi hs x]
  refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_
  rw [DFinsupp.notMem_support_iff] at hk
  rw [proj_apply, hk]; rfl

variable (hid : ∀ k, IsIdeal μ (S k))

include hid in
lemma mul_proj_left {k : ι} {s : V} (hsk : s ∈ S k) (u : V) : μ s u = μ s (proj hi hs k u) := by
  conv_lhs => rw [sum_proj_univ hi hs u]
  rw [map_sum, Finset.sum_eq_single k]
  · intro l _ hl
    have h1 : μ s (proj hi hs l u) ∈ S k := (hid k _ _ hsk).2
    have h2 : μ s (proj hi hs l u) ∈ S l := (hid l _ _ (proj_mem hi hs l u)).1
    exact Submodule.disjoint_def.1 (hi.pairwiseDisjoint (Ne.symm hl)) _ h1 h2
  · intro h; exact absurd (Finset.mem_univ k) h

include hid in
lemma mul_proj_right {k : ι} {s : V} (hsk : s ∈ S k) (u : V) : μ u s = μ (proj hi hs k u) s := by
  conv_lhs => rw [sum_proj_univ hi hs u]
  rw [map_sum, LinearMap.sum_apply, Finset.sum_eq_single k]
  · intro l _ hl
    have h1 : μ (proj hi hs l u) s ∈ S k := (hid k _ _ hsk).1
    have h2 : μ (proj hi hs l u) s ∈ S l := (hid l _ _ (proj_mem hi hs l u)).2
    exact Submodule.disjoint_def.1 (hi.pairwiseDisjoint (Ne.symm hl)) _ h1 h2
  · intro h; exact absurd (Finset.mem_univ k) h

variable (hgr : ∀ k, S k = S k ⊓ G.part 0 ⊔ S k ⊓ G.part 1)

include hgr in
lemma proj_part (k : ι) {i : ZMod 2} {x : V} (hx : x ∈ G.part i) : proj hi hs k x ∈ G.part i := by
  classical
  have hdec : ∀ l, ∃ a ∈ G.part i, ∃ b ∈ G.part (i + 1), a + b = proj hi hs l x ∧ a ∈ S l ∧ b ∈ S l := by
    intro l
    obtain ⟨v0, h0, v1, h1, hv⟩ := G.exists_decomp (proj hi hs l x)
    obtain ⟨c0, c1⟩ := comp_mem' (hgr l) (proj_mem hi hs l x) h0 h1 hv
    rcases Grading.part_cases i with rfl | rfl
    · exact ⟨v0, h0, v1, by simpa using h1, hv, c0, c1⟩
    · exact ⟨v1, h1, v0, by simpa [show (1 + 1 : ZMod 2) = 0 from rfl] using h0,
        by rw [add_comm]; exact hv, c1, c0⟩
  choose a ha b hb hab haS hbS using hdec
  have hsum : ∑ l, b l = x - ∑ l, a l := by
    conv_rhs => rw [sum_proj_univ hi hs x]
    rw [eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => by rw [add_comm, hab]
  have hB : ∑ l, b l = 0 := by
    have m1 : ∑ l, b l ∈ G.part (i + 1) := Submodule.sum_mem _ fun l _ => hb l
    have m2 : ∑ l, b l ∈ G.part i := hsum ▸ Submodule.sub_mem _ hx (Submodule.sum_mem _ fun l _ => ha l)
    exact G.mem_both m2 m1
  have hbk : b k = 0 := by
    have := congrArg (proj hi hs k) hB
    rw [map_sum, map_zero, Finset.sum_eq_single k] at this
    · rwa [proj_self hi hs (hbS k)] at this
    · intro l _ hl; exact proj_ne hi hs (Ne.symm hl) (hbS l)
    · intro h; exact absurd (Finset.mem_univ k) h
  rw [← hab k, hbk, add_zero]; exact ha k

include hi hs hid hgr in
/-- **Lemma `lem:ss` (C).** A direct sum of graded ideals which are simple superalgebras is
semisimple. -/
theorem lem_ss_C {δ : K} (h : IsDNovSuper δ G)
    (hsimp : ∀ k, IsSimpleSuper (subGrading G (S k) (fun x hx y _ => (hid k y x hx).2) (hgr k))) :
    IsSemisimpleS G := by
  classical
  intro J hJ ⟨n, hn⟩
  have hcl : ∀ k, ∀ x ∈ S k, ∀ y ∈ S k, μ x y ∈ S k := fun k x hx y _ => (hid k y x hx).2
  -- `𝔖_k² = 𝔖_k`
  have hsq : ∀ k, S k ≤ prodSp μ (S k) (S k) := by
    intro k
    let μB := subMult μ (S k) (hcl k)
    have hQ := lem_ss_A (isDNovSuper_sub h (S k) (hcl k) (hgr k)) (I := ⊤)
      ⟨fun x y _ => ⟨trivial, trivial⟩, by
        rw [top_inf_eq, top_inf_eq, (subGrading G (S k) (hcl k) (hgr k)).compl.sup_eq_top]⟩
    rcases (hsimp k).2 _ hQ with h0 | h0
    · exfalso; apply (hsimp k).1; ext x y
      have : μB x y ∈ prodSp μB ⊤ ⊤ := mul_mem_prodSp trivial trivial
      rw [h0, Submodule.mem_bot] at this
      have := congrArg Subtype.val this
      simpa [μB] using this
    · intro s hs'
      have : (⟨s, hs'⟩ : S k) ∈ prodSp μB ⊤ ⊤ := by rw [h0]; trivial
      have hmap : (prodSp μB ⊤ ⊤).map (S k).subtype ≤ prodSp μ (S k) (S k) := by
        rw [prodSp, Submodule.map_span]
        refine Submodule.span_le.2 ?_
        rintro _ ⟨_, ⟨a, -, b, -, rfl⟩, rfl⟩
        exact mul_mem_prodSp a.2 b.2
      exact hmap ⟨_, this, rfl⟩
  -- each projection of `𝓙` is zero
  have hP : ∀ k, ∀ u ∈ J, proj hi hs k u = 0 := by
    intro k
    let P : Submodule K (S k) := (J.map (proj hi hs k)).comap (S k).subtype
    have hPmem : ∀ u ∈ J, (⟨proj hi hs k u, proj_mem hi hs k u⟩ : S k) ∈ P := fun u hu => ⟨u, hu, rfl⟩
    have hPgr : IsGradedIdeal (subGrading G (S k) (hcl k) (hgr k)) P := by
      refine ⟨fun y w hw => ?_, ?_⟩
      · obtain ⟨u, hu, hwu⟩ := hw
        replace hwu : proj hi hs k u = (w : V) := hwu
        have e1 : μ y (w : V) = proj hi hs k (μ y u) := by
          rw [← hwu, ← mul_proj_left hi hs hid y.2 u, proj_self hi hs ((hid k _ _ y.2).2)]
        have e2 : μ (w : V) y = proj hi hs k (μ u y) := by
          rw [← hwu, ← mul_proj_right hi hs hid y.2 u, proj_self hi hs ((hid k _ _ y.2).1)]
        exact ⟨⟨μ y u, (hJ.1 y u hu).1, by rw [← e1]; rfl⟩, ⟨μ u y, (hJ.1 y u hu).2, by rw [← e2]; rfl⟩⟩
      · refine le_antisymm (fun w hw => ?_) (sup_le inf_le_left inf_le_left)
        obtain ⟨u, hu, hwu⟩ := hw
        replace hwu : proj hi hs k u = (w : V) := hwu
        obtain ⟨u0, h0, u1, h1, rfl⟩ := G.exists_decomp u
        obtain ⟨c0, c1⟩ := comp_mem' hJ.2 hu h0 h1 rfl
        have e : w = ⟨proj hi hs k u0, proj_mem hi hs k u0⟩ + ⟨proj hi hs k u1, proj_mem hi hs k u1⟩ :=
          Subtype.ext (by rw [← hwu]; simp)
        rw [e]
        exact Submodule.add_mem_sup ⟨hPmem u0 c0, proj_part hi hs hgr k h0⟩
          ⟨hPmem u1 c1, proj_part hi hs hgr k h1⟩
    rcases (hsimp k).2 P hPgr with h0 | h0
    · intro u hu
      have := hPmem u hu
      rw [h0, Submodule.mem_bot] at this
      exact congrArg Subtype.val this
    · exfalso
      -- `𝔖_k ⊆ 𝓙`
      have hSJ : S k ≤ J := by
        refine le_trans (hsq k) (prodSp_le fun a ha b hb => ?_)
        have : (⟨b, hb⟩ : S k) ∈ P := h0 ▸ Submodule.mem_top
        obtain ⟨u, hu, hbu⟩ := this
        replace hbu : proj hi hs k u = b := hbu
        have : μ a b = μ a u := by
          rw [mul_proj_left hi hs hid ha u]; congr 1; exact hbu.symm
        rw [this]; exact (hJ.1 a u hu).1
      have hd : ∀ m, S k ≤ dser μ J m := by
        intro m
        induction m with
        | zero => exact hSJ
        | succ m ih => exact le_trans (hsq k) (prodSp_mono ih ih)
      have hbot : S k = ⊥ := eq_bot_iff.2 (hn ▸ hd n)
      apply (hsimp k).1
      ext x y
      have hx : (x : V) ∈ (⊥ : Submodule K V) := hbot ▸ x.2
      rw [Submodule.mem_bot] at hx
      simp [show x = 0 from Subtype.ext hx]
  rw [eq_bot_iff]
  intro u hu
  rw [Submodule.mem_bot, sum_proj_univ hi hs u]
  exact Finset.sum_eq_zero fun k _ => hP k u hu

end DNov
