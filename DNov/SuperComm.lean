import DNov.ThmE1

/-!
# §5: `A² = A`, supercommutative simple superalgebras (`lem:supercomm`)

* `sq_top`: `𝔄² = 𝔄` for a simple `δ`-Novikov superalgebra;
* `eq_zero_of_R3`: a linear map vanishing on all `(xz)t` (homogeneous `x, z, t`) vanishes, since
  `𝔄^{<3>} = 𝔄`;
* `supercomm_final`: a simple `δ`-Novikov superalgebra in which all supercommutators of homogeneous
  elements vanish has `𝔄₁ = 0` and is commutative and associative (the end of the proof of `thm:E`
  together with `lem:supercomm`).
-/

set_option linter.unusedSectionVars false

namespace DNov

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V] {δ : K} {μ : Mult K V}
  {G : Grading μ}

omit [CharZero K] in
lemma top_graded : IsGradedIdeal G ⊤ :=
  ⟨fun _ _ _ => ⟨trivial, trivial⟩, by rw [top_inf_eq, top_inf_eq, G.compl.sup_eq_top]⟩

omit [CharZero K] in
lemma prodSp_ind {I J : Submodule K V} {p : V → Prop} (h0 : p 0)
    (hadd : ∀ x y, p x → p y → p (x + y)) (hsmul : ∀ (c : K) x, p x → p (c • x))
    (hgen : ∀ a ∈ I, ∀ b ∈ J, p (μ a b)) {v : V} (hv : v ∈ prodSp μ I J) : p v := by
  induction hv using Submodule.span_induction with
  | mem x hx => obtain ⟨a, ha, b, hb, rfl⟩ := hx; exact hgen a ha b hb
  | zero => exact h0
  | add x y _ _ hx hy => exact hadd x y hx hy
  | smul c x _ hx => exact hsmul c x hx

omit [CharZero K] in
/-- `𝔄² = 𝔄` -/
lemma sq_top (hS : IsDNovSuper δ G) (hs : IsSimpleSuper G) : prodSp μ ⊤ ⊤ = ⊤ := by
  rcases hs.2 _ (lem_ss_A hS top_graded) with h0 | h0
  · exfalso; apply hs.1; ext x y
    have : μ x y ∈ prodSp μ ⊤ ⊤ := mul_mem_prodSp trivial trivial
    rw [h0, Submodule.mem_bot] at this; simp [this]
  · exact h0

omit [CharZero K] in
/-- if `𝔄² = 𝔄`, a linear map vanishing on all `(xz)t` with homogeneous `x, z, t` is zero -/
lemma eq_zero_of_R3 (hsq : prodSp μ ⊤ ⊤ = ⊤) {W : Type*} [AddCommGroup W] [Module K W]
    (f : V →ₗ[K] W)
    (h : ∀ i j k x z t, x ∈ G.part i → z ∈ G.part j → t ∈ G.part k → f (μ (μ x z) t) = 0)
    (v : V) : f v = 0 := by
  have h3 : ∀ x z t, f (μ (μ x z) t) = 0 := by
    intro x z t
    induction x using G.induction with
    | hh i x hx =>
      induction z using G.induction with
      | hh j z hz =>
        induction t using G.induction with
        | hh k t ht => exact h i j k x z t hx hz ht
        | hadd t t' h1 h2 => simp only [map_add, h1, h2, add_zero]
      | hadd z z' h1 h2 => simp only [map_add, LinearMap.add_apply, h1, h2, add_zero]
    | hadd x x' h1 h2 => simp only [map_add, LinearMap.add_apply, h1, h2, add_zero]
  have h2 : ∀ p ∈ prodSp μ ⊤ ⊤, ∀ t, f (μ p t) = 0 := by
    intro p hp
    refine prodSp_ind (p := fun p => ∀ t, f (μ p t) = 0) (fun t => by simp) ?_ ?_ ?_ hp
    · intro x y hx hy t; simp only [map_add, LinearMap.add_apply, hx, hy, add_zero]
    · intro c x hx t; simp only [map_smul, LinearMap.smul_apply, hx, smul_zero]
    · intro a _ b _ t; exact h3 a b t
  have hv : v ∈ prodSp μ ⊤ ⊤ := by rw [hsq]; trivial
  refine prodSp_ind (p := fun v => f v = 0) (by simp) ?_ ?_ ?_ hv
  · intro x y hx hy; simp only [map_add, hx, hy, add_zero]
  · intro c x hx; simp only [map_smul, hx, smul_zero]
  · intro a _ b _; exact h2 a (by rw [hsq]; trivial) b

omit [CharZero K] in
/-- the span of homogeneous elements is graded -/
lemma span_homog_graded {S : Set V} (hS : ∀ s ∈ S, ∃ i, s ∈ G.part i) :
    Submodule.span K S = Submodule.span K S ⊓ G.part 0 ⊔ Submodule.span K S ⊓ G.part 1 := by
  refine le_antisymm (Submodule.span_le.2 fun s hs => ?_) (sup_le inf_le_left inf_le_left)
  obtain ⟨i, hi⟩ := hS s hs
  rcases Grading.part_cases i with rfl | rfl
  · exact Submodule.mem_sup_left ⟨Submodule.subset_span hs, hi⟩
  · exact Submodule.mem_sup_right ⟨Submodule.subset_span hs, hi⟩

/-! ## supercommutative simple superalgebras -/

section final

variable (hS : IsDNovSuper δ G) (hs : IsSimpleSuper G)
  (hsc : ∀ pa pb a b, a ∈ G.part pa → b ∈ G.part pb → scom μ pa pb a b = 0)
include hS hsc

omit [CharZero K] in
lemma scom_eq {pa pb : ZMod 2} {a b : V} (ha : a ∈ G.part pa) (hb : b ∈ G.part pb) :
    μ a b = sgn (K := K) pa pb • μ b a := sub_eq_zero.1 (hsc pa pb a b ha hb)

omit [CharZero K] in
/-- associativity for homogeneous elements -/
lemma assoc_homog {px py pz : ZMod 2} {x y z : V} (hx : x ∈ G.part px) (hy : y ∈ G.part py)
    (hz : z ∈ G.part pz) : μ (μ x y) z = μ x (μ y z) := by
  rw [scom_eq hS hsc hx (G.mul_mem _ _ _ _ hy hz), hS.2 _ _ _ _ _ _ hy hz hx,
    scom_eq hS hsc hy hx, map_smul, LinearMap.smul_apply, smul_smul, smul_smul, sgn_add_right]
  have e1 := sgn_mul_self (K := K) px py
  have e2 := sgn_mul_self (K := K) px pz
  rw [sgn_comm pz px, sgn_comm py px]
  calc μ (μ x y) z = (sgn (K := K) px py * sgn px py * (sgn px pz * sgn px pz)) • μ (μ x y) z := by
        rw [e1, e2, mul_one, one_smul]
    _ = _ := by congr 1; ring

omit [CharZero K] in
lemma assoc_all (x y z : V) : μ (μ x y) z = μ x (μ y z) := by
  induction x using G.induction with
  | hh i x hx =>
    induction y using G.induction with
    | hh j y hy =>
      induction z using G.induction with
      | hh k z hz => exact assoc_homog hS hsc hx hy hz
      | hadd z z' h1 h2 => simp only [map_add, h1, h2]
    | hadd y y' h1 h2 => simp only [map_add, LinearMap.add_apply, h1, h2]
  | hadd x x' h1 h2 => simp only [map_add, LinearMap.add_apply, h1, h2]

include hs in
/-- `lem:supercomm`: `𝔄₁ = 0` -/
lemma odd_bot : G.part 1 = ⊥ := by
  rw [eq_bot_iff]
  intro y hy
  rw [Submodule.mem_bot]
  have hyy : μ y y = 0 := by
    have e := scom_eq hS hsc hy hy
    rw [sgn11, neg_one_smul] at e
    have : (2 : K) • μ y y = 0 := by rw [two_smul]; nth_rewrite 1 [e]; exact neg_add_cancel _
    exact (smul_eq_zero.1 this).resolve_left two_ne_zero
  -- `J = ℂy + 𝔄y`
  let S : Set V := {y} ∪ {w | ∃ i a, a ∈ G.part i ∧ w = μ a y}
  let J := Submodule.span K S
  have hSh : ∀ s ∈ S, ∃ i, s ∈ G.part i := by
    rintro s (rfl | ⟨i, a, ha, rfl⟩)
    · exact ⟨1, hy⟩
    · exact ⟨i + 1, G.mul_mem _ _ _ _ ha hy⟩
  have hAy : ∀ a, μ a y ∈ J := by
    intro a
    induction a using G.induction with
    | hh i a ha => exact Submodule.subset_span (Or.inr ⟨i, a, ha, rfl⟩)
    | hadd a a' h1 h2 => rw [map_add, LinearMap.add_apply]; exact J.add_mem h1 h2
  have hyx : ∀ x, μ y x ∈ J := by
    intro x
    induction x using G.induction with
    | hh i x hx => rw [scom_eq hS hsc hy hx]; exact J.smul_mem _ (hAy x)
    | hadd x x' h1 h2 => rw [map_add]; exact J.add_mem h1 h2
  -- `J` is an ideal
  have hid : ∀ u ∈ J, ∀ x, μ x u ∈ J ∧ μ u x ∈ J := by
    intro u hu
    induction hu using Submodule.span_induction with
    | mem s hs' =>
      intro x
      rcases hs' with rfl | ⟨i, a, ha, rfl⟩
      · exact ⟨hAy x, hyx x⟩
      · refine ⟨by rw [← assoc_all hS hsc]; exact hAy _, ?_⟩
        rw [assoc_all hS hsc]
        induction x using G.induction with
        | hh j x hx => rw [scom_eq hS hsc hy hx, map_smul, ← assoc_all hS hsc]; exact J.smul_mem _ (hAy _)
        | hadd x x' h1 h2 => rw [map_add, map_add]; exact J.add_mem h1 h2
    | zero => intro x; simp
    | add u v _ _ h1 h2 => intro x; rw [map_add, map_add, LinearMap.add_apply]
                           exact ⟨J.add_mem (h1 x).1 (h2 x).1, J.add_mem (h1 x).2 (h2 x).2⟩
    | smul c u _ h1 => intro x; rw [map_smul, map_smul, LinearMap.smul_apply]
                       exact ⟨J.smul_mem _ (h1 x).1, J.smul_mem _ (h1 x).2⟩
  have hJg : IsGradedIdeal G J := ⟨fun x u hu => hid u hu x, span_homog_graded hSh⟩
  -- `J² = 0`
  have hya : ∀ a, μ y (μ a y) = 0 := by
    intro a
    rw [← assoc_all hS hsc]
    induction a using G.induction with
    | hh i a ha => rw [scom_eq hS hsc hy ha, map_smul, LinearMap.smul_apply, assoc_all hS hsc, hyy,
        map_zero, smul_zero]
    | hadd a a' h1 h2 => rw [map_add, map_add, LinearMap.add_apply, h1, h2, add_zero]
  have hsq : ∀ u ∈ J, ∀ v ∈ J, μ u v = 0 := by
    have hgen : ∀ s ∈ S, ∀ t ∈ S, μ s t = 0 := by
      rintro s (rfl | ⟨i, a, ha, rfl⟩) t (rfl | ⟨j, b, hb, rfl⟩)
      · exact hyy
      · exact hya b
      · rw [assoc_all hS hsc, hyy, map_zero]
      · rw [assoc_all hS hsc, hya, map_zero]
    intro u hu v hv
    induction hu using Submodule.span_induction with
    | mem s hs' =>
      induction hv using Submodule.span_induction with
      | mem t ht => exact hgen s hs' t ht
      | zero => simp
      | add v w _ _ h1 h2 => rw [map_add, h1, h2, add_zero]
      | smul c v _ h1 => rw [map_smul, h1, smul_zero]
    | zero => simp
    | add u w _ _ h1 h2 => rw [map_add, LinearMap.add_apply, h1, h2, add_zero]
    | smul c u _ h1 => rw [map_smul, LinearMap.smul_apply, h1, smul_zero]
  rcases hs.2 J hJg with h0 | h0
  · have : y ∈ J := Submodule.subset_span (Or.inl rfl)
    rwa [h0, Submodule.mem_bot] at this
  · exfalso; apply hs.1; ext a b
    simpa using hsq a (h0 ▸ trivial) b (h0 ▸ trivial)

include hs in
/-- the end of the proof of `thm:E`: `𝔄₁ = 0`, and `𝔄` is commutative and associative -/
theorem supercomm_final :
    G.part 1 = ⊥ ∧ (∀ x y, μ x y = μ y x) ∧ (∀ x y z, μ (μ x y) z = μ x (μ y z)) := by
  have hodd := odd_bot hS hs hsc
  have hev : ∀ v, v ∈ G.part 0 := by
    intro v
    obtain ⟨v0, h0, v1, h1, rfl⟩ := G.exists_decomp v
    rw [hodd, Submodule.mem_bot] at h1
    rw [h1, add_zero]; exact h0
  refine ⟨hodd, fun x y => ?_, assoc_all hS hsc⟩
  rw [scom_eq hS hsc (hev x) (hev y), sgn00, one_smul]

end final

end DNov
