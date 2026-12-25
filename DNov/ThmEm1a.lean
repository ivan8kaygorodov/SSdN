import DNov.SuperComm
import DNov.SIdentities_A

/-!
# §5: Theorem `thm:E`, case `δ = −1`, first part

* `IsECent`: even elements of the centroid (`lem:centroid`); a nonzero one is bijective
  (`ecent_bij`);
* `T_ecent`: `T_{z,t} = R_t R_z` (`|z| = |t|`) lies in the even centroid;
* `exists_even_T`: some `T_{z,t}` with even `z, t` is nonzero;
* `anov_odd_bot`: `𝔄₁ = 0`.
-/

set_option linter.unusedSectionVars false

namespace DNov

open Module

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V] {μ : Mult K V}
  {G : Grading μ}

omit [CharZero K] in
lemma z2_11_a : (1 + 1 : ZMod 2) = 0 := by decide

omit [CharZero K] in
lemma zmod2_add_self (p : ZMod 2) : p + p = 0 := by
  rcases Grading.part_cases p with rfl | rfl <;> decide

/-- even elements of the centroid: `T(xy) = xT(y) = T(x)y`, `T` preserves the grading -/
def IsECent (G : Grading μ) (T : End K V) : Prop :=
  (∀ x y, T (μ x y) = μ x (T y)) ∧ (∀ x y, T (μ x y) = μ (T x) y) ∧
    ∀ i, ∀ v ∈ G.part i, T v ∈ G.part i

omit [CharZero K] in
/-- `lem:centroid`: a nonzero even centroid element of a simple superalgebra is bijective -/
lemma ecent_bij (hs : IsSimpleSuper G) {T : End K V} (hT : IsECent G T) (h0 : T ≠ 0) :
    Function.Bijective T := by
  constructor
  · have hk : IsGradedIdeal G (LinearMap.ker T) := by
      refine ⟨fun x y hy => ⟨?_, ?_⟩, le_antisymm (fun v hv => ?_) (sup_le inf_le_left inf_le_left)⟩
      · rw [LinearMap.mem_ker] at hy ⊢; rw [hT.1, hy, map_zero]
      · rw [LinearMap.mem_ker] at hy ⊢; rw [hT.2.1, hy, map_zero, LinearMap.zero_apply]
      · obtain ⟨v0, h0', v1, h1, rfl⟩ := G.exists_decomp v
        rw [LinearMap.mem_ker, map_add] at hv
        obtain ⟨e0, e1⟩ := G.eq_zero_of_add (hT.2.2 0 v0 h0') (hT.2.2 1 v1 h1) hv
        exact Submodule.add_mem_sup ⟨e0, h0'⟩ ⟨e1, h1⟩
    rcases hs.2 _ hk with h | h
    · exact LinearMap.ker_eq_bot.1 h
    · exact absurd (LinearMap.ext fun v => by
        have : v ∈ LinearMap.ker T := h ▸ Submodule.mem_top
        simpa using this) h0
  · have hr : IsGradedIdeal G (LinearMap.range T) := by
      refine ⟨fun x y hy => ?_, le_antisymm (fun v hv => ?_) (sup_le inf_le_left inf_le_left)⟩
      · obtain ⟨w, rfl⟩ := hy
        exact ⟨⟨μ x w, hT.1 x w⟩, ⟨μ w x, hT.2.1 w x⟩⟩
      · obtain ⟨w, rfl⟩ := hv
        obtain ⟨w0, h0', w1, h1, rfl⟩ := G.exists_decomp w
        rw [map_add]
        exact Submodule.add_mem_sup ⟨⟨w0, rfl⟩, hT.2.2 0 w0 h0'⟩ ⟨⟨w1, rfl⟩, hT.2.2 1 w1 h1⟩
    rcases hs.2 _ hr with h | h
    · exfalso; apply h0; ext v
      have : T v ∈ LinearMap.range T := ⟨v, rfl⟩
      rw [h, Submodule.mem_bot] at this; simpa using this
    · exact LinearMap.range_eq_top.1 h

section anov

variable (hS : IsDNovSuper (-1 : K) G)
include hS

/-- `((xy)z)t = x((yz)t)` for homogeneous `z, t` and all `x, y` -/
lemma sid3A_all {pz pt : ZMod 2} {z t : V} (hz : z ∈ G.part pz) (ht : t ∈ G.part pt) (x y : V) :
    μ (μ (μ x y) z) t = μ x (μ (μ y z) t) := by
  induction x using G.induction with
  | hh i x hx =>
    induction y using G.induction with
    | hh j y hy => exact sid3A hS one_ne_zero i j pz pt hx hy hz ht
    | hadd y y' h1 h2 => simp only [map_add, LinearMap.add_apply, h1, h2]
  | hadd x x' h1 h2 => simp only [map_add, LinearMap.add_apply, h1, h2]

omit [CharZero K] in
/-- `((xy)z)t = ((xz)t)y` when `|z| = |t|` -/
lemma T_right {p : ZMod 2} {z t : V} (hz : z ∈ G.part p) (ht : t ∈ G.part p) (x y : V) :
    μ (μ (μ x y) z) t = μ (μ (μ x z) t) y := by
  induction x using G.induction with
  | hh i x hx =>
    induction y using G.induction with
    | hh j y hy =>
      rw [hS.2 _ _ _ _ _ _ hx hy hz, map_smul, LinearMap.smul_apply,
        hS.2 _ _ _ _ _ _ (G.mul_mem _ _ _ _ hx hz) hy ht, smul_smul, ← sgn_add_right,
        zmod2_add_self, sgn_zero_right, one_smul]
    | hadd y y' h1 h2 => simp only [map_add, LinearMap.add_apply, h1, h2]
  | hadd x x' h1 h2 => simp only [map_add, LinearMap.add_apply, h1, h2]

/-- `T_{z,t} = R_t R_z` is an even centroid element when `|z| = |t|` -/
lemma T_ecent {p : ZMod 2} {z t : V} (hz : z ∈ G.part p) (ht : t ∈ G.part p) :
    IsECent G (R μ t * R μ z) := by
  refine ⟨fun x y => ?_, fun x y => ?_, fun i v hv => ?_⟩
  · simp only [mul_apply_eq_comp, R_apply]; exact sid3A_all hS hz ht x y
  · simp only [mul_apply_eq_comp, R_apply]; exact T_right hS hz ht x y
  · simp only [mul_apply_eq_comp, R_apply]
    have := G.mul_mem _ _ _ _ (G.mul_mem _ _ _ _ hv hz) ht
    rwa [add_assoc, zmod2_add_self, add_zero] at this

variable (hs : IsSimpleSuper G)
include hs

/-- some `T_{z,t}` with even `z, t` is nonzero -/
lemma exists_even_T : ∃ z t, z ∈ G.part 0 ∧ t ∈ G.part 0 ∧ R μ t * R μ z ≠ 0 := by
  by_contra hall
  push Not at hall
  -- odd `z, t`
  have hodd : ∀ z t, z ∈ G.part 1 → t ∈ G.part 1 → R μ t * R μ z = 0 := by
    intro z t hz ht
    by_contra hne
    have hb := ecent_bij hs (T_ecent hS hz ht) hne
    have hinj : Function.Injective (R μ z) := fun a b hab => hb.1 (by
      simp only [mul_apply_eq_comp]; rw [hab])
    have hz0 : R μ z = 0 := by
      ext v
      apply hinj
      have := congrArg (fun f : End K V => f v) (odd_sq hS hz)
      simpa using this
    exact hne (by rw [hz0, mul_zero])
  have hsame : ∀ p z t, z ∈ G.part p → t ∈ G.part p → ∀ v, μ (μ v z) t = 0 := by
    intro p z t hz ht v
    rcases Grading.part_cases p with rfl | rfl
    · simpa using congrArg (fun f : End K V => f v) (hall z t hz ht)
    · simpa using congrArg (fun f : End K V => f v) (hodd z t hz ht)
  have h4 : ∀ i j k x z t, x ∈ G.part i → z ∈ G.part j → t ∈ G.part k → ∀ s ps, s ∈ G.part ps →
      μ (μ (μ x z) t) s = 0 := by
    intro i j k x z t hx hz ht s ps hs'
    rcases Grading.part_cases j with rfl | rfl <;> rcases Grading.part_cases k with rfl | rfl <;>
      rcases Grading.part_cases ps with rfl | rfl <;>
      first
      | (rw [hsame _ z t hz ht x, map_zero, LinearMap.zero_apply])
      | (exact hsame _ t s ht hs' (μ x z))
      | (rw [hS.2 _ _ _ _ _ _ (G.mul_mem _ _ _ _ hx hz) ht hs', hsame _ z s hz hs' x, map_zero,
            LinearMap.zero_apply, smul_zero])
  apply hs.1
  ext a b
  simp only [LinearMap.zero_apply]
  induction b using G.induction with
  | hh ps s hs' =>
    exact eq_zero_of_R3 (G := G) (sq_top hS hs) (μ.flip s)
      (fun i j k x z t hx hz ht => h4 i j k x z t hx hz ht s ps hs') a
  | hadd b b' h1 h2 => rw [map_add, h1, h2, add_zero]

/-- `J = R_{z₀}` is bijective for even `z₀, t₀` with `T_{z₀,t₀} ≠ 0` -/
lemma J_bij {z t : V} (hz : z ∈ G.part 0) (ht : t ∈ G.part 0) (hT : R μ t * R μ z ≠ 0) :
    Function.Bijective (R μ z) := by
  have hb := ecent_bij hs (T_ecent hS hz ht) hT
  have hc : R μ t * R μ z = R μ z * R μ t := by
    rw [lem_sop hS ht hz, sgn_zero_left, one_smul]
  refine ⟨fun a b hab => hb.1 (by simp only [mul_apply_eq_comp]; rw [hab]), fun v => ?_⟩
  obtain ⟨w, hw⟩ := hb.2 v
  exact ⟨R μ t w, by rw [hc] at hw; simpa using hw⟩

/-- `𝔄₁ = 0` for a simple anti-Novikov superalgebra -/
theorem anov_odd_bot : G.part 1 = ⊥ := by
  obtain ⟨z0, t0, hz0, ht0, hT⟩ := exists_even_T hS hs
  have hJ := J_bij hS hs hz0 ht0 hT
  -- `R_t = 0` for odd `t`
  have hRt : ∀ t, t ∈ G.part 1 → ∀ u, μ u t = 0 := by
    intro t ht
    let X : End K V := R μ t * R μ z0
    have hXL : ∀ x y, X (μ x y) = μ x (X y) := fun x y => by
      simp only [X, mul_apply_eq_comp, R_apply]; exact sid3A_all hS hz0 ht x y
    -- `X(ys) = ±X(y)s`
    have hXR : ∀ y ps s, s ∈ G.part ps → μ (X y) s = sgn (K := K) ps 1 • X (μ y s) := by
      intro y ps s hs'
      induction y using G.induction with
      | hh i y hy =>
        simp only [X, mul_apply_eq_comp, R_apply]
        rw [hS.2 _ _ _ _ _ _ hy hs' hz0, sgn_zero_right, one_smul,
          hS.2 _ _ _ _ _ _ (G.mul_mem _ _ _ _ hy hz0) hs' ht, smul_smul, sgn_mul_self, one_smul]
      | hadd y y' h1 h2 => simp only [map_add, LinearMap.add_apply, h1, h2, smul_add]
    have hXX : ∀ v, X (X v) = 0 := by
      intro v
      induction v using G.induction with
      | hh i v hv =>
        simp only [X, mul_apply_eq_comp, R_apply]
        have hw := G.mul_mem _ _ _ _ hv hz0
        rw [hS.2 _ _ _ _ _ _ hw ht hz0, sgn_zero_right, one_smul]
        have := congrArg (fun f : End K V => f (μ (μ v z0) z0)) (odd_sq hS ht)
        simpa using this
      | hadd v v' h1 h2 => rw [map_add, map_add, h1, h2, add_zero]
    have hM : IsGradedIdeal G (LinearMap.range X) := by
      refine ⟨fun x y hy => ?_, le_antisymm (fun v hv => ?_) (sup_le inf_le_left inf_le_left)⟩
      · obtain ⟨w, rfl⟩ := hy
        refine ⟨⟨μ x w, hXL x w⟩, ?_⟩
        induction x using G.induction with
        | hh ps s hs' => rw [hXR w ps s hs']; exact Submodule.smul_mem _ _ ⟨_, rfl⟩
        | hadd s s' h1 h2 => rw [map_add]; exact Submodule.add_mem _ h1 h2
      · obtain ⟨w, rfl⟩ := hv
        obtain ⟨w0, h0, w1, h1, rfl⟩ := G.exists_decomp w
        have m0 : X w0 ∈ G.part 1 := by
          have := G.mul_mem _ _ _ _ (G.mul_mem _ _ _ _ h0 hz0) ht; simpa [X] using this
        have m1 : X w1 ∈ G.part 0 := by
          have := G.mul_mem _ _ _ _ (G.mul_mem _ _ _ _ h1 hz0) ht
          simpa [X, z2_11_a] using this
        rw [map_add, add_comm]
        exact Submodule.add_mem_sup ⟨⟨w1, rfl⟩, m1⟩ ⟨⟨w0, rfl⟩, m0⟩
    have hX0 : X = 0 := by
      rcases hs.2 _ hM with h | h
      · ext v; have : X v ∈ LinearMap.range X := ⟨v, rfl⟩
        rw [h, Submodule.mem_bot] at this; simpa using this
      · exfalso; apply hs.1; ext a b
        have hall : ∀ v, X v = 0 := fun v => by
          obtain ⟨w, hw⟩ := (h ▸ Submodule.mem_top : v ∈ LinearMap.range X)
          rw [← hw, hXX]
        have hall' : ∀ v : V, v = 0 := fun v => by
          obtain ⟨w, hw⟩ := (h ▸ Submodule.mem_top : v ∈ LinearMap.range X)
          rw [← hw, hall]
        simp [hall' a]
    intro u
    obtain ⟨w, rfl⟩ := hJ.2 u
    have := congrArg (fun f : End K V => f w) hX0
    simpa [X] using this
  -- `𝔄₁` is a graded ideal
  have hI : IsGradedIdeal G (G.part 1) := by
    refine ⟨fun x y hy => ⟨by rw [hRt y hy x]; exact Submodule.zero_mem _, ?_⟩, ?_⟩
    · induction x using G.induction with
      | hh i x hx =>
        rcases Grading.part_cases i with rfl | rfl
        · simpa using G.mul_mem _ _ _ _ hy hx
        · rw [hRt x hx y]; exact Submodule.zero_mem _
      | hadd x x' h1 h2 => rw [map_add]; exact Submodule.add_mem _ h1 h2
    · exact le_antisymm (fun v hv => Submodule.mem_sup_right (Submodule.mem_inf.2 ⟨hv, hv⟩)) (sup_le inf_le_left inf_le_left)
  rcases hs.2 _ hI with h | h
  · exact h
  · exfalso; apply hs.1; ext a b
    simp [hRt b (h ▸ Submodule.mem_top)]

end anov

end DNov
