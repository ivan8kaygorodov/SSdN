import DNov.SuperComm

/-!
# §5: Theorem `thm:E` for `δ ∉ {0, 1, −1}`

`𝓘 = span{(⋯([a,b]y₁)⋯)y_k}` is a graded ideal; `𝓘 = 𝔄` would give `𝔄^{<3>} = 0`; hence `𝓘 = 0`,
`𝔄` is supercommutative, and `supercomm_final` applies.
-/

set_option linter.unusedSectionVars false

namespace DNov

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V] {δ : K} {μ : Mult K V}
  {G : Grading μ}

section

variable (hS : IsDNovSuper δ G) (hs : IsSimpleSuper G) (hδ : δ ≠ 0 ∧ δ ≠ 1 ∧ δ ≠ -1)
include hS hs hδ

/-- `𝔄𝓒 = 0` -/
lemma AC_zero {pa pb : ZMod 2} {a b : V} (ha : a ∈ G.part pa) (hb : b ∈ G.part pb) (v : V) :
    μ v (scom μ pa pb a b) = 0 :=
  eq_zero_of_R3 (G := G) (sq_top hS hs) (μ.flip (scom μ pa pb a b))
    (fun _ _ _ _ _ _ hx hz ht => slem_id4 hS hδ hx ha hb hz ht) v

/-- the span `𝓘` of all left-normed products of supercommutators -/
def Icom (G : Grading μ) : Submodule K V := Submodule.span K {u | ∃ n i, SC G n i u}

lemma Icom_mulR {u : V} (hu : u ∈ Icom G) (y : V) : μ u y ∈ Icom G := by
  induction hu using Submodule.span_induction with
  | mem u hu' =>
    obtain ⟨n, i, hn⟩ := hu'
    induction y using G.induction with
    | hh j y hy => exact Submodule.subset_span ⟨n + 1, i + j, hn.step hy⟩
    | hadd y y' h1 h2 => rw [map_add]; exact Submodule.add_mem _ h1 h2
  | zero => simp
  | add u v _ _ h1 h2 => rw [map_add, LinearMap.add_apply]; exact Submodule.add_mem _ h1 h2
  | smul c u _ h1 => rw [map_smul, LinearMap.smul_apply]; exact Submodule.smul_mem _ _ h1

lemma Icom_mulL {u : V} (hu : u ∈ Icom G) (x : V) : μ x u ∈ Icom G := by
  induction hu using Submodule.span_induction generalizing x with
  | mem u hu' =>
    obtain ⟨n, i, hn⟩ := hu'
    induction hn generalizing x with
    | base ha hb => rw [AC_zero hS hs hδ ha hb]; exact Submodule.zero_mem _
    | step hn' hy ih =>
      rename_i n i j u' y
      induction x using G.induction with
      | hh px x hx =>
        have e := hS.1 _ _ _ _ _ _ hx hn'.mem hy
        have : μ x (μ u' y) = δ • μ (μ x u') y - sgn (K := K) px i • (δ • μ (μ u' x) y - μ u' (μ x y)) := by
          linear_combination (norm := module) -e
        rw [this]
        refine Submodule.sub_mem _ (Submodule.smul_mem _ _ (Icom_mulR hS hs hδ (ih x) y))
          (Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.smul_mem _ _ ?_) ?_))
        · exact Submodule.subset_span ⟨n + 2, i + px + j, (hn'.step hx).step hy⟩
        · exact Submodule.subset_span ⟨n + 1, i + (px + j), hn'.step (G.mul_mem _ _ _ _ hx hy)⟩
      | hadd x x' h1 h2 => rw [map_add, LinearMap.add_apply]; exact Submodule.add_mem _ h1 h2
  | zero => simp
  | add u v _ _ h1 h2 => rw [map_add]; exact Submodule.add_mem _ (h1 x) (h2 x)
  | smul c u _ h1 => rw [map_smul]; exact Submodule.smul_mem _ _ (h1 x)

lemma Icom_graded : IsGradedIdeal G (Icom G) :=
  ⟨fun x u hu => ⟨Icom_mulL hS hs hδ hu x, Icom_mulR hS hs hδ hu x⟩,
    span_homog_graded fun _ ⟨_, i, h⟩ => ⟨i, h.mem⟩⟩

/-- `(xu)z = 0` for all `u ∈ 𝓘` -/
lemma Icom_R3 {u : V} (hu : u ∈ Icom G) (x z : V) : μ (μ x u) z = 0 := by
  induction hu using Submodule.span_induction with
  | mem u hu' =>
    obtain ⟨n, i, hn⟩ := hu'
    match n, hn with
    | 0, SC.base ha hb => rw [AC_zero hS hs hδ ha hb]; simp
    | 1, SC.step (SC.base ha hb) hy =>
      induction x using G.induction with
      | hh px x hx =>
        induction z using G.induction with
        | hh pz z hz => exact slem_Y hS hδ hx ha hb hz hy
        | hadd z z' h1 h2 => simp only [map_add, h1, h2, add_zero]
      | hadd x x' h1 h2 => simp only [map_add, LinearMap.add_apply, h1, h2, add_zero]
    | m + 2, hn =>
      have : μ x u = 0 := by
        induction x using G.induction with
        | hh px x hx => exact slem_id6 hS hδ hn hx
        | hadd x x' h1 h2 => rw [map_add, LinearMap.add_apply, h1, h2, add_zero]
      rw [this]; simp
  | zero => simp
  | add u v _ _ h1 h2 => rw [map_add, map_add, LinearMap.add_apply, h1, h2, add_zero]
  | smul c u _ h1 => rw [map_smul, map_smul, LinearMap.smul_apply, h1, smul_zero]

lemma Icom_bot : Icom G = ⊥ := by
  rcases hs.2 _ (Icom_graded hS hs hδ) with h0 | h0
  · exact h0
  · exfalso; apply hs.1
    have hsq := sq_top hS hs
    ext a b
    have ha : a ∈ prodSp μ ⊤ ⊤ := by rw [hsq]; trivial
    refine prodSp_ind (p := fun a => μ a b = 0) (by simp) ?_ ?_ ?_ ha
    · intro x y hx hy; simp only [map_add, LinearMap.add_apply, hx, hy, add_zero]
    · intro c x hx; simp only [map_smul, LinearMap.smul_apply, hx, smul_zero]
    · intro x _ v _; exact Icom_R3 hS hs hδ (h0 ▸ trivial) x b

end

/-- **Theorem `thm:E`**, the case `δ ∉ {0, 1, −1}`: a simple `δ`-Novikov superalgebra of arbitrary
dimension has `𝔄₁ = 0` and is commutative and associative. -/
theorem thm_E_generic (hS : IsDNovSuper δ G) (hs : IsSimpleSuper G) (hδ : δ ≠ 0 ∧ δ ≠ 1 ∧ δ ≠ -1) :
    G.part 1 = ⊥ ∧ (∀ x y, μ x y = μ y x) ∧ (∀ x y z, μ (μ x y) z = μ x (μ y z)) := by
  refine supercomm_final hS hs fun pa pb a b ha hb => ?_
  have : scom μ pa pb a b ∈ Icom G :=
    Submodule.subset_span ⟨0, pa + pb, SC.base ha hb⟩
  rwa [Icom_bot hS hs hδ, Submodule.mem_bot] at this

end DNov
