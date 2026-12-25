import DNov.ThmBOne

/-!
# §4: Lemma `lem:ss`

For a submodule `𝓘` (regarded as a subalgebra): `sq 𝓘 = 𝓘²`, the derived series `dser`, right powers
`rpowI`, and the powers `npow` (all products of `n` elements with any brackets). Semisimple = no
nonzero solvable graded ideals.
-/

set_option linter.unusedSectionVars false

namespace DNov

open Module Module.End

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {μ : Mult K V} {G : Grading μ}

/-- `𝓘𝓙` -/
def prodSp (μ : Mult K V) (I J : Submodule K V) : Submodule K V :=
  Submodule.span K {z | ∃ a ∈ I, ∃ b ∈ J, z = μ a b}

/-- the derived series `𝓘^{(1)} = 𝓘`, `𝓘^{(k+1)} = 𝓘^{(k)}𝓘^{(k)}` (indexed from `0`) -/
def dser (μ : Mult K V) (I : Submodule K V) : ℕ → Submodule K V
  | 0 => I
  | n + 1 => prodSp μ (dser μ I n) (dser μ I n)

/-- right powers of `𝓘` -/
def rpowI (μ : Mult K V) (I : Submodule K V) : ℕ → Submodule K V
  | 0 => I
  | n + 1 => prodSp μ (rpowI μ I n) I

/-- `𝓘^n`: products of `n+1` elements of `𝓘` with arbitrary brackets -/
def npow (μ : Mult K V) (I : Submodule K V) : ℕ → Submodule K V
  | 0 => I
  | n + 1 => ⨆ (i : Fin (n + 1)), prodSp μ (npow μ I i) (npow μ I (n - i))
decreasing_by all_goals omega

def IsSolvableI (μ : Mult K V) (I : Submodule K V) : Prop := ∃ n, dser μ I n = ⊥
def IsRightNilI (μ : Mult K V) (I : Submodule K V) : Prop := ∃ n, rpowI μ I n = ⊥
def IsNilpotentI (μ : Mult K V) (I : Submodule K V) : Prop := ∃ n, npow μ I n = ⊥

/-- semisimple: no nonzero solvable graded ideals -/
def IsSemisimpleS (G : Grading μ) : Prop :=
  ∀ I : Submodule K V, IsGradedIdeal G I → IsSolvableI μ I → I = ⊥

lemma comp_mem' {J : Submodule K V} (hJ : J = J ⊓ G.part 0 ⊔ J ⊓ G.part 1) {x x0 x1 : V} (hx : x ∈ J)
    (h0 : x0 ∈ G.part 0) (h1 : x1 ∈ G.part 1) (hs : x0 + x1 = x) : x0 ∈ J ∧ x1 ∈ J := by
  obtain ⟨a, ⟨haJ, ha⟩, b, ⟨hbJ, hb⟩, hab⟩ := Submodule.mem_sup.1 (hJ ▸ hx : x ∈ J ⊓ G.part 0 ⊔ J ⊓ G.part 1)
  have e : a - x0 = x1 - b := by rw [sub_eq_sub_iff_add_eq_add, hab, add_comm, hs]
  have hz : a - x0 = 0 := G.mem_both (i := 0) (Submodule.sub_mem _ ha h0) (by rw [e]; simpa using Submodule.sub_mem _ h1 hb)
  have ha' : a = x0 := sub_eq_zero.1 hz
  have hb' : b = x1 := by
    have : x1 - b = 0 := by rw [← e, hz]
    exact (sub_eq_zero.1 this).symm
  exact ⟨ha' ▸ haJ, hb' ▸ hbJ⟩

lemma prodSp_le {I J L : Submodule K V} (h : ∀ a ∈ I, ∀ b ∈ J, μ a b ∈ L) : prodSp μ I J ≤ L :=
  Submodule.span_le.2 fun _ ⟨a, ha, b, hb, e⟩ => e ▸ h a ha b hb

lemma mul_mem_prodSp {I J : Submodule K V} {a b : V} (ha : a ∈ I) (hb : b ∈ J) :
    μ a b ∈ prodSp μ I J := Submodule.subset_span ⟨a, ha, b, hb, rfl⟩

/-- `lem:ss` (A): `𝓘²` is a graded ideal for every graded ideal `𝓘` -/
theorem lem_ss_A {δ : K} (h : IsDNovSuper δ G) {I : Submodule K V} (hI : IsGradedIdeal G I) :
    IsGradedIdeal G (prodSp μ I I) := by
  -- products of homogeneous elements of `𝓘` generate `𝓘²`
  have hgen : prodSp μ I I = Submodule.span K {z | ∃ i j a b, a ∈ I ⊓ G.part i ∧ b ∈ I ⊓ G.part j ∧ z = μ a b} := by
    refine le_antisymm (prodSp_le fun a ha b hb => ?_) (Submodule.span_le.2 ?_)
    · have ha' : a ∈ I ⊓ G.part 0 ⊔ I ⊓ G.part 1 := hI.2 ▸ ha
      have hb' : b ∈ I ⊓ G.part 0 ⊔ I ⊓ G.part 1 := hI.2 ▸ hb
      obtain ⟨a0, ha0, a1, ha1, rfl⟩ := Submodule.mem_sup.1 ha'
      obtain ⟨b0, hb0, b1, hb1, rfl⟩ := Submodule.mem_sup.1 hb'
      simp only [map_add, LinearMap.add_apply]
      refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) (Submodule.add_mem _ ?_ ?_) <;>
        exact Submodule.subset_span ⟨_, _, _, _, by assumption, by assumption, rfl⟩
    · rintro _ ⟨i, j, a, b, ha, hb, rfl⟩; exact mul_mem_prodSp ha.1 hb.1
  refine ⟨fun x y hy => ?_, ?_⟩
  · rw [hgen] at hy ⊢
    induction hy using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨i, j, a, b, ha, hb, rfl⟩ := hz
      obtain ⟨x0, hx0, x1, hx1, rfl⟩ := G.exists_decomp x
      have key : ∀ k x, x ∈ G.part k → μ x (μ a b) ∈ Submodule.span K
            {z | ∃ i j a b, a ∈ I ⊓ G.part i ∧ b ∈ I ⊓ G.part j ∧ z = μ a b} ∧
          μ (μ a b) x ∈ Submodule.span K {z | ∃ i j a b, a ∈ I ⊓ G.part i ∧ b ∈ I ⊓ G.part j ∧ z = μ a b} := by
        intro k x hx
        have hxa := hI.1 x a ha.1
        have hxb := hI.1 x b hb.1
        constructor
        · -- `x(ab) = δ(xa)b − ±(δ(ax)b − a(xb))`
          have e := h.1 k i j x a b hx ha.2 hb.2
          have : μ x (μ a b) = δ • μ (μ x a) b - sgn (K := K) k i • (δ • μ (μ a x) b - μ a (μ x b)) := by
            rw [← e]; abel
          rw [this]
          refine Submodule.sub_mem _ (Submodule.smul_mem _ _ ?_) (Submodule.smul_mem _ _
            (Submodule.sub_mem _ (Submodule.smul_mem _ _ ?_) ?_))
          · obtain ⟨u0, hu0, u1, hu1, hu⟩ := G.exists_decomp (μ x a)
            obtain ⟨c0, c1⟩ := comp_mem' hI.2 hxa.1 hu0 hu1 hu
            rw [← hu, map_add, LinearMap.add_apply]
            exact Submodule.add_mem _ (Submodule.subset_span ⟨0, j, _, _, ⟨c0, hu0⟩, hb, rfl⟩)
              (Submodule.subset_span ⟨1, j, _, _, ⟨c1, hu1⟩, hb, rfl⟩)
          · obtain ⟨u0, hu0, u1, hu1, hu⟩ := G.exists_decomp (μ a x)
            obtain ⟨c0, c1⟩ := comp_mem' hI.2 hxa.2 hu0 hu1 hu
            rw [← hu, map_add, LinearMap.add_apply]
            exact Submodule.add_mem _ (Submodule.subset_span ⟨0, j, _, _, ⟨c0, hu0⟩, hb, rfl⟩)
              (Submodule.subset_span ⟨1, j, _, _, ⟨c1, hu1⟩, hb, rfl⟩)
          · obtain ⟨u0, hu0, u1, hu1, hu⟩ := G.exists_decomp (μ x b)
            obtain ⟨c0, c1⟩ := comp_mem' hI.2 hxb.1 hu0 hu1 hu
            rw [← hu, map_add]
            exact Submodule.add_mem _ (Submodule.subset_span ⟨i, 0, _, _, ha, ⟨c0, hu0⟩, rfl⟩)
              (Submodule.subset_span ⟨i, 1, _, _, ha, ⟨c1, hu1⟩, rfl⟩)
        · -- `(ab)x = ±(ax)b`
          rw [h.2 i j k a b x ha.2 hb.2 hx]
          refine Submodule.smul_mem _ _ ?_
          obtain ⟨u0, hu0, u1, hu1, hu⟩ := G.exists_decomp (μ a x)
          obtain ⟨c0, c1⟩ := comp_mem' hI.2 hxa.2 hu0 hu1 hu
          rw [← hu, map_add, LinearMap.add_apply]
          exact Submodule.add_mem _ (Submodule.subset_span ⟨0, j, _, _, ⟨c0, hu0⟩, hb, rfl⟩)
            (Submodule.subset_span ⟨1, j, _, _, ⟨c1, hu1⟩, hb, rfl⟩)
      simp only [map_add, LinearMap.add_apply]
      exact ⟨Submodule.add_mem _ (key 0 x0 hx0).1 (key 1 x1 hx1).1,
        Submodule.add_mem _ (key 0 x0 hx0).2 (key 1 x1 hx1).2⟩
    | zero => simp
    | add u v _ _ hu hv =>
      simp only [map_add, LinearMap.add_apply]
      exact ⟨Submodule.add_mem _ hu.1 hv.1, Submodule.add_mem _ hu.2 hv.2⟩
    | smul c u _ hu =>
      simp only [map_smul, LinearMap.smul_apply]
      exact ⟨Submodule.smul_mem _ _ hu.1, Submodule.smul_mem _ _ hu.2⟩
  · refine le_antisymm (fun z hz => ?_) (sup_le inf_le_left inf_le_left)
    rw [hgen] at hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨i, j, a, b, ha, hb, rfl⟩ := hz
      have hm : μ a b ∈ prodSp μ I I := mul_mem_prodSp ha.1 hb.1
      rcases Grading.part_cases (i + j) with hij | hij
      · exact Submodule.mem_sup_left ⟨hm, hij ▸ G.mul_mem i j _ _ ha.2 hb.2⟩
      · exact Submodule.mem_sup_right ⟨hm, hij ▸ G.mul_mem i j _ _ ha.2 hb.2⟩
    | zero => exact Submodule.zero_mem _
    | add u v _ _ hu hv => exact Submodule.add_mem _ hu hv
    | smul c u _ hu => exact Submodule.smul_mem _ _ hu

section ssB

variable {I : Submodule K V}

lemma npow_zero (I : Submodule K V) : npow μ I 0 = I := by rw [npow]

lemma npow_one (I : Submodule K V) : npow μ I 1 = prodSp μ I I := by
  rw [npow]; simp [npow]

lemma prodSp_mono {I I' J J' : Submodule K V} (h1 : I ≤ I') (h2 : J ≤ J') :
    prodSp μ I J ≤ prodSp μ I' J' :=
  prodSp_le fun a ha b hb => mul_mem_prodSp (h1 ha) (h2 hb)

lemma rpowI_le_npow (I : Submodule K V) (n : ℕ) : rpowI μ I n ≤ npow μ I n := by
  induction n with
  | zero => rw [npow_zero]; exact le_of_eq (by rw [rpowI])
  | succ n ih =>
    rw [rpowI, npow]
    refine le_trans (prodSp_mono ih le_rfl) (le_iSup_of_le ⟨n, by omega⟩ ?_)
    simp only [Nat.sub_self, npow_zero]; exact le_rfl

lemma dser_le (hI : IsIdeal μ I) (n : ℕ) : dser μ I n ≤ I := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact prodSp_le fun a _ b hb => (hI a b (ih hb)).1

lemma dser_le_rpowI (hI : IsIdeal μ I) (n : ℕ) : dser μ I n ≤ rpowI μ I n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact prodSp_mono ih (dser_le hI n)

lemma dser_graded {δ : K} (h : IsDNovSuper δ G) (hI : IsGradedIdeal G I) (n : ℕ) :
    IsGradedIdeal G (dser μ I n) := by
  induction n with
  | zero => exact hI
  | succ n ih => exact lem_ss_A h ih

/-- `lem:ss` (B): the four characterizations of semisimplicity -/
theorem lem_ss_B {δ : K} (h : IsDNovSuper δ G) :
    (IsSemisimpleS G ↔ ∀ I, IsGradedIdeal G I → IsRightNilI μ I → I = ⊥) ∧
    (IsSemisimpleS G ↔ ∀ I, IsGradedIdeal G I → IsNilpotentI μ I → I = ⊥) ∧
    (IsSemisimpleS G ↔ ∀ I, IsGradedIdeal G I → prodSp μ I I = ⊥ → I = ⊥) := by
  -- the chain `I² = 0 ⇒ nilpotent ⇒ right nilpotent ⇒ solvable`
  have c1 : ∀ I : Submodule K V, prodSp μ I I = ⊥ → IsNilpotentI μ I := fun I h0 => ⟨1, by rw [npow_one, h0]⟩
  have c2 : ∀ I : Submodule K V, IsNilpotentI μ I → IsRightNilI μ I := fun I ⟨n, hn⟩ =>
    ⟨n, eq_bot_iff.2 (hn ▸ rpowI_le_npow I n)⟩
  have c3 : ∀ I : Submodule K V, IsIdeal μ I → IsRightNilI μ I → IsSolvableI μ I := fun I hI ⟨n, hn⟩ =>
    ⟨n, eq_bot_iff.2 (hn ▸ dser_le_rpowI hI n)⟩
  -- no ideals with zero square ⇒ semisimple
  have key : (∀ I, IsGradedIdeal G I → prodSp μ I I = ⊥ → I = ⊥) → IsSemisimpleS G := by
    intro hz I hI ⟨n, hn⟩
    by_contra hne
    -- the last nonzero term of the derived series
    have : ∃ k, dser μ I k ≠ ⊥ ∧ dser μ I (k + 1) = ⊥ := by
      by_contra hc; push Not at hc
      have : ∀ k, dser μ I k ≠ ⊥ := fun k => by
        induction k with
        | zero => exact hne
        | succ k ih => exact fun h0 => ih (by by_contra h'; exact (hc k h') h0) |> fun x => x
      exact this n hn
    obtain ⟨k, hk, hk1⟩ := this
    exact hk (hz _ (dser_graded h hI k) hk1)
  refine ⟨⟨fun hs I hI hr => hs I hI (c3 I hI.1 hr), fun hr => key fun I hI h0 => hr I hI (c2 I (c1 I h0))⟩,
    ⟨fun hs I hI hn => hs I hI (c3 I hI.1 (c2 I hn)), fun hn => key fun I hI h0 => hn I hI (c1 I h0)⟩,
    ⟨fun hs I hI h0 => hs I hI (c3 I hI.1 (c2 I (c1 I h0))), key⟩⟩

end ssB

end DNov
