import DNov.SRoots

/-!
# §2.2: superalgebras — `lem:sop`, graded root subspaces, `lem:sroot`

`G` is a `ℤ₂`-grading of `(V, μ)` and `IsDNovSuper δ G`. The root decomposition is taken with
respect to `P = 𝔄₀` (`PComm` by `lem:sop`).
-/

set_option linter.unusedSectionVars false

namespace DNov

open Module Module.End

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {μ : Mult K V}

namespace Grading

variable (G : Grading μ)

lemma exists_decomp (v : V) : ∃ v0 ∈ G.part 0, ∃ v1 ∈ G.part 1, v0 + v1 = v :=
  Submodule.mem_sup.1 (G.compl.sup_eq_top ▸ Submodule.mem_top)

/-- induction over homogeneous components -/
lemma induction {p : V → Prop} (hh : ∀ i x, x ∈ G.part i → p x)
    (hadd : ∀ x y, p x → p y → p (x + y)) (v : V) : p v := by
  obtain ⟨v0, h0, v1, h1, rfl⟩ := G.exists_decomp v
  exact hadd _ _ (hh 0 v0 h0) (hh 1 v1 h1)

lemma eq_zero_of_add {x y : V} (hx : x ∈ G.part 0) (hy : y ∈ G.part 1) (h : x + y = 0) :
    x = 0 ∧ y = 0 := by
  have hx' : x = -y := eq_neg_of_add_eq_zero_left h
  have : x ∈ G.part 0 ⊓ G.part 1 := ⟨hx, hx' ▸ Submodule.neg_mem _ hy⟩
  rw [G.compl.inf_eq_bot, Submodule.mem_bot] at this
  subst this
  exact ⟨rfl, by simpa using h⟩

lemma mem_both {i : ZMod 2} {x : V} (h1 : x ∈ G.part i) (h2 : x ∈ G.part (i + 1)) : x = 0 := by
  have hb : G.part i ⊓ G.part (i + 1) = ⊥ := by
    by_cases hi : i = 0
    · subst hi; simpa using G.compl.inf_eq_bot
    · have hi1 := zmod2_eq_one hi; subst hi1
      rw [show (1 + 1 : ZMod 2) = 0 from rfl, inf_comm]; exact G.compl.inf_eq_bot
  have : x ∈ G.part i ⊓ G.part (i + 1) := ⟨h1, h2⟩
  rwa [hb, Submodule.mem_bot] at this

omit G in
lemma part_cases (i : ZMod 2) : i = 0 ∨ i = 1 := by
  by_cases h : i = 0
  · exact Or.inl h
  · exact Or.inr (zmod2_eq_one h)

end Grading

variable {δ : K} {G : Grading μ}

/-- Lemma `lem:sop`: `R_z R_y = (−1)^{|y||z|} R_y R_z` -/
theorem lem_sop (h : IsDNovSuper δ G) {j k : ZMod 2} {y z : V} (hy : y ∈ G.part j)
    (hz : z ∈ G.part k) : R μ z * R μ y = sgn (K := K) j k • (R μ y * R μ z) := by
  ext x
  revert x
  refine G.induction (fun i x hx => ?_) (fun a b ha hb => ?_)
  · simp only [Module.End.mul_apply, R_apply, LinearMap.smul_apply]
    exact h.2 i j k x y z hx hy hz
  · simp only [map_add, LinearMap.add_apply, ha, hb, smul_add]

/-- the even right multiplications commute with all right multiplications -/
theorem pcomm_even (h : IsDNovSuper δ G) : PComm μ (G.part 0) := by
  intro p hp y
  revert y
  refine G.induction (fun i y hy => ?_) (fun a b ha hb => ?_)
  · have := lem_sop h hy hp
    rw [sgn_zero_right, one_smul] at this
    exact this
  · rw [R_add, mul_add, add_mul, ha, hb]

/-- `R_y² = 0` for odd `y` -/
theorem odd_sq (h : IsDNovSuper δ G) [CharZero K] {y : V} (hy : y ∈ G.part 1) :
    R μ y * R μ y = 0 := by
  have := lem_sop h hy hy
  simp only [sgn, and_self, ite_true, neg_smul, one_smul] at this
  have h2 : (2 : K) • (R μ y * R μ y) = 0 := by rw [two_smul]; nth_rw 1 [this]; abel
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

/-- every root subspace is graded -/
lemma prs_graded (h : IsDNovSuper δ G) {χ : G.part 0 → K} {x : V} (hx : x ∈ prs μ (G.part 0) χ)
    {x0 x1 : V} (h0 : x0 ∈ G.part 0) (h1 : x1 ∈ G.part 1) (hsum : x0 + x1 = x) :
    x0 ∈ prs μ (G.part 0) χ ∧ x1 ∈ prs μ (G.part 0) χ := by
  rw [mem_prs] at hx
  have hpres : ∀ (p : G.part 0) (i : ZMod 2) (k : ℕ) (v : V), v ∈ G.part i →
      ((R μ p - χ p • (1 : End K V)) ^ k) v ∈ G.part i := by
    intro p i k v hv
    induction k with
    | zero => simpa using hv
    | succ k ih =>
      rw [pow_succ', Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply,
        Module.End.one_apply, R_apply]
      refine Submodule.sub_mem _ ?_ (Submodule.smul_mem _ _ ih)
      have := G.mul_mem i 0 _ _ ih p.2
      rwa [add_zero] at this
  have key : ∀ p : G.part 0, ∃ k : ℕ, ((R μ p - χ p • (1 : End K V)) ^ k) x0 = 0 ∧
      ((R μ p - χ p • (1 : End K V)) ^ k) x1 = 0 := by
    intro p
    obtain ⟨k, hk⟩ := hx p
    rw [← hsum, map_add] at hk
    exact ⟨k, G.eq_zero_of_add (hpres p 0 k _ h0) (hpres p 1 k _ h1) hk⟩
  exact ⟨mem_prs.2 fun q => (key q).imp fun _ h => h.1, mem_prs.2 fun q => (key q).imp fun _ h => h.2⟩

lemma rs_sub_smul_mem_p {P : Submodule K V} (hP : PComm μ P) {l : Module.Dual K P} {x : V}
    (hx : x ∈ prsD μ P l) (z : P) (k : ℕ) :
    ((R μ z - l z • (1 : End K V)) ^ k) x ∈ prsD μ P l := by
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      Module.End.one_apply]
    exact Submodule.sub_mem _ (prs_invariant hP l z ih) (Submodule.smul_mem _ _ ih)

section sroot

variable [IsAlgClosed K] [FiniteDimensional K V]

/-- the projection `π_κ` for the super root decomposition -/
noncomputable def piS (h : IsDNovSuper δ G) (κ : Module.Dual K (G.part 0)) : V →ₗ[K] V :=
  open Classical in
  proj (p := prsD μ (G.part 0)) (prs_decomp (pcomm_even h)).2.1 (prs_decomp (pcomm_even h)).1 κ

variable (h : IsDNovSuper δ G)

lemma piS_comm (κ : Module.Dual K (G.part 0)) (v z : V) : piS h κ (μ v z) = μ (piS h κ v) z := by
  classical
  exact proj_comm (p := prsD μ (G.part 0)) _ _ (R μ z)
    (fun i v hv => prs_invariant (pcomm_even h) i z hv) κ v

lemma piS_ne {κ l : Module.Dual K (G.part 0)} (hne : κ ≠ l) {v : V} (hv : v ∈ prsD μ (G.part 0) l) :
    piS h κ v = 0 := by
  classical
  exact proj_ne (p := prsD μ (G.part 0)) _ _ hne hv

lemma piS_mem (κ : Module.Dual K (G.part 0)) (v : V) : piS h κ v ∈ prsD μ (G.part 0) κ := by
  classical
  exact proj_mem (p := prsD μ (G.part 0)) _ _ κ v

lemma mem_of_piS {l : Module.Dual K (G.part 0)} {v : V} (hv : ∀ κ, κ ≠ l → piS h κ v = 0) :
    v ∈ prsD μ (G.part 0) l := by
  classical
  exact mem_of_proj (p := prsD μ (G.part 0)) _ _ hv

lemma mem_iSup_of_piS (S : Set (Module.Dual K (G.part 0))) {v : V}
    (hv : ∀ κ, κ ∉ S → piS h κ v = 0) : v ∈ ⨆ κ ∈ S, prsD μ (G.part 0) κ := by
  classical
  exact mem_iSup_of_proj (p := prsD μ (G.part 0)) _ _ S hv

lemma sgn_sq (i j : ZMod 2) : sgn (K := K) i j * sgn i j = 1 := by
  unfold sgn; split_ifs <;> ring

/-- Lemma `lem:sroot` -/
theorem lem_sroot {l κ : Module.Dual K (G.part 0)} (h1 : κ ≠ l) (h2 : l ≠ δ • κ) (y : V) {x : V}
    (hx : x ∈ prsD μ (G.part 0) l) : piS h κ (μ y x) = 0 := by
  have hP := pcomm_even h
  -- choose an even `z` with `δκ(z) ≠ λ(z)`
  obtain ⟨z, hz⟩ : ∃ z : G.part 0, l z ≠ δ * κ z := by
    by_contra hc; push Not at hc
    exact h2 (LinearMap.ext fun z => by simpa using hc z)
  -- the homogeneous case
  have hom : ∀ i j x y, x ∈ G.part i → y ∈ G.part j → x ∈ prsD μ (G.part 0) l →
      piS h κ (μ y x) = 0 := by
    intro i j x y hxi hyj hxl
    let T : End K V := R μ z - l z • (1 : End K V)
    have hT : ∀ v, v ∈ G.part i → v ∈ prsD μ (G.part 0) l → T v ∈ G.part i ∧ T v ∈ prsD μ (G.part 0) l := by
      intro v hv hvl
      refine ⟨Submodule.sub_mem _ (by simpa using G.mul_mem i 0 _ _ hv z.2) (Submodule.smul_mem _ _ hv),
        Submodule.sub_mem _ (prs_invariant hP l z hvl) (Submodule.smul_mem _ _ hvl)⟩
    have step : ∀ x', x' ∈ G.part i → x' ∈ prsD μ (G.part 0) l →
        (δ • R μ z - l z • (1 : End K V)) (piS h κ (μ y x')) = piS h κ (μ y (T x')) := by
      intro x' hx' hx'l
      have hs := h.1 i j 0 x' y z hx' hyj z.2
      have hid : δ • μ (μ y x') z - l z • μ y x' =
          sgn (K := K) i j • (δ • μ (μ x' y) z - μ x' (μ y z)) + μ y (μ x' z - l z • x') := by
        rw [hs, smul_smul, sgn_sq, one_smul]
        simp only [map_sub, map_smul]; abel
      have hin : sgn (K := K) i j • (δ • μ (μ x' y) z - μ x' (μ y z)) ∈ prsD μ (G.part 0) l :=
        Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.smul_mem _ _ (prs_invariant hP l z
          (prs_invariant hP l y hx'l))) (prs_invariant hP l _ hx'l))
      have := congrArg (piS h κ) hid
      rw [map_add, piS_ne h h1 hin, zero_add, map_sub, map_smul, map_smul, piS_comm] at this
      simpa [T, LinearMap.sub_apply, LinearMap.smul_apply] using this
    have iter : ∀ k : ℕ, ((T ^ k) x ∈ G.part i ∧ (T ^ k) x ∈ prsD μ (G.part 0) l) ∧
        ((δ • R μ z - l z • (1 : End K V)) ^ k) (piS h κ (μ y x)) = piS h κ (μ y ((T ^ k) x)) := by
      intro k
      induction k with
      | zero => simp [hxi, hxl]
      | succ k ih =>
        obtain ⟨⟨hk1, hk2⟩, hk⟩ := ih
        refine ⟨?_, ?_⟩
        · rw [pow_succ', Module.End.mul_apply]; exact hT _ hk1 hk2
        · rw [pow_succ', Module.End.mul_apply, hk, step _ hk1 hk2, pow_succ', Module.End.mul_apply]
    obtain ⟨k, hk⟩ := (mem_prs.1 hxl) z
    have hA := (iter k).2
    rw [show (T ^ k) x = 0 from hk, map_zero, map_zero] at hA
    by_contra hv
    obtain ⟨m, hm⟩ := (mem_prs.1 (piS_mem h κ (μ y x))) z
    apply hz
    refine eig_unique hv ((mem_maxGenEigenspace _ _ _).2 ⟨k, hA⟩)
      ((mem_maxGenEigenspace _ _ _).2 ⟨m, ?_⟩)
    have e : δ • R μ z - (δ * κ z) • (1 : End K V) = δ • (R μ z - κ z • (1 : End K V)) := by module
    rw [e, smul_pow, LinearMap.smul_apply, hm, smul_zero]
  -- extend linearly
  obtain ⟨x0, h0, x1, h1', rfl⟩ := G.exists_decomp x
  obtain ⟨hx0, hx1⟩ := prs_graded h hx h0 h1' rfl
  obtain ⟨y0, hy0, y1, hy1, rfl⟩ := G.exists_decomp y
  simp only [map_add, LinearMap.add_apply]
  rw [hom 0 0 _ _ h0 hy0 hx0, hom 0 1 _ _ h0 hy1 hx0, hom 1 0 _ _ h1' hy0 hx1,
    hom 1 1 _ _ h1' hy1 hx1]
  simp

end sroot

section snil

variable [IsAlgClosed K] [FiniteDimensional K V] [CharZero K]

/-- the extension of `λ ∈ 𝔄₀*` by zero on `𝔄₁` -/
noncomputable def lext (G : Grading μ) (l : Module.Dual K (G.part 0)) : Module.Dual K V :=
  l ∘ₗ Submodule.projectionOnto (G.part 0) (G.part 1) G.compl

lemma lext_even (l : Module.Dual K (G.part 0)) (p : G.part 0) : lext G l p = l p := by
  simp [lext, Submodule.projectionOnto_apply_left]

lemma lext_odd (l : Module.Dual K (G.part 0)) {q : V} (hq : q ∈ G.part 1) : lext G l q = 0 := by
  simp [lext, Submodule.projectionOnto_apply_of_mem_right G.compl hq]

variable (h : IsDNovSuper δ G)

include h in
/-- Lemma `lem:snil`: a nonzero root subspace contains a nonzero homogeneous `w` with
`w x = λ(x) w` for all `x` (`λ` extended by `0` on `𝔄₁`) -/
theorem lem_snil_eigvec (l : Module.Dual K (G.part 0)) (hl : prsD μ (G.part 0) l ≠ ⊥) :
    ∃ w ∈ prsD μ (G.part 0) l, w ≠ 0 ∧ (∃ i, w ∈ G.part i) ∧ ∀ y, μ w y = lext G l y • w := by
  have hP := pcomm_even h
  let b0 := Module.finBasis K (G.part 0)
  let b1 := Module.finBasis K (G.part 1)
  let T0 : List (End K V) := List.ofFn fun i => R μ (b0 i) - l (b0 i) • (1 : End K V)
  let T1 : List (End K V) := List.ofFn fun i => R μ (b1 i)
  -- all operators are homogeneous (map `𝔄ₖ` to `𝔄_{k+d}`)
  have homog : ∀ T ∈ T0 ++ T1, ∃ d : ZMod 2, ∀ k v, v ∈ G.part k → T v ∈ G.part (k + d) := by
    intro T hT
    rcases List.mem_append.1 hT with hT | hT
    · simp only [T0, List.mem_ofFn] at hT; obtain ⟨i, rfl⟩ := hT
      refine ⟨0, fun k v hv => ?_⟩
      simp only [add_zero, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, R_apply]
      exact Submodule.sub_mem _ (by simpa using G.mul_mem k 0 _ _ hv (b0 i).2) (Submodule.smul_mem _ _ hv)
    · simp only [T1, List.mem_ofFn] at hT; obtain ⟨i, rfl⟩ := hT
      exact ⟨1, fun k v hv => G.mul_mem k 1 _ _ hv (b1 i).2⟩
  have hcomm0 : ∀ i (S : End K V), (∃ y, S = R μ y) → Commute (R μ (b0 i) - l (b0 i) • (1 : End K V)) S := by
    rintro i S ⟨y, rfl⟩
    exact (Commute.sub_left (hP _ (b0 i).2 y) ((Commute.one_left _).smul_left _))
  obtain ⟨w, hw, hw0, hall⟩ := common_kernel (T0 ++ T1) (prsD μ (G.part 0) l)
    (by
      intro A hA B hB
      rcases List.mem_append.1 hA with hA | hA <;> rcases List.mem_append.1 hB with hB | hB
      · simp only [T0, List.mem_ofFn] at hA hB; obtain ⟨i, rfl⟩ := hA; obtain ⟨j, rfl⟩ := hB
        refine ⟨1, by rw [one_smul]; exact (Commute.sub_right (hcomm0 i _ ⟨_, rfl⟩)
          ((Commute.one_right _).smul_right _))⟩
      · simp only [T0, T1, List.mem_ofFn] at hA hB; obtain ⟨i, rfl⟩ := hA; obtain ⟨j, rfl⟩ := hB
        exact ⟨1, by rw [one_smul]; exact hcomm0 i _ ⟨_, rfl⟩⟩
      · simp only [T0, T1, List.mem_ofFn] at hA hB; obtain ⟨i, rfl⟩ := hA; obtain ⟨j, rfl⟩ := hB
        exact ⟨1, by rw [one_smul]; exact (hcomm0 j _ ⟨_, rfl⟩).symm⟩
      · simp only [T1, List.mem_ofFn] at hA hB; obtain ⟨i, rfl⟩ := hA; obtain ⟨j, rfl⟩ := hB
        exact ⟨_, lem_sop h (b1 j).2 (b1 i).2⟩)
    (by
      intro T hT v hv
      rcases List.mem_append.1 hT with hT | hT
      · simp only [T0, List.mem_ofFn] at hT; obtain ⟨i, rfl⟩ := hT
        simpa using rs_sub_smul_mem_p hP hv (b0 i) 1
      · simp only [T1, List.mem_ofFn] at hT; obtain ⟨i, rfl⟩ := hT
        exact prs_invariant hP l _ hv)
    (by
      intro T hT v hv
      rcases List.mem_append.1 hT with hT | hT
      · simp only [T0, List.mem_ofFn] at hT; obtain ⟨i, rfl⟩ := hT
        exact (mem_prs.1 hv) (b0 i)
      · simp only [T1, List.mem_ofFn] at hT; obtain ⟨i, rfl⟩ := hT
        exact ⟨2, by rw [pow_two, odd_sq h (b1 i).2]; rfl⟩)
    (Submodule.exists_mem_ne_zero_of_ne_bot hl)
  -- pass to a homogeneous component
  obtain ⟨w0, h0, w1, h1, rfl⟩ := G.exists_decomp w
  obtain ⟨hw0l, hw1l⟩ := prs_graded h hw h0 h1 rfl
  have hcomp : ∀ T ∈ T0 ++ T1, T w0 = 0 ∧ T w1 = 0 := by
    intro T hT
    obtain ⟨d, hd⟩ := homog T hT
    have := hall T hT
    rw [map_add] at this
    rcases Grading.part_cases d with rfl | rfl
    · exact G.eq_zero_of_add (by simpa using hd 0 _ h0) (by simpa using hd 1 _ h1) this
    · have := G.eq_zero_of_add
        (by have := hd 1 _ h1; rwa [show (1 + 1 : ZMod 2) = 0 from rfl] at this)
        (by simpa using hd 0 _ h0)
        (by rw [add_comm]; exact this)
      exact ⟨this.2, this.1⟩
  -- the eigen-property for a vector killed by all operators
  have heig : ∀ u, (∀ T ∈ T0 ++ T1, T u = 0) → ∀ y, μ u y = lext G l y • u := by
    intro u hu y
    obtain ⟨y0, hy0, y1, hy1, rfl⟩ := G.exists_decomp y
    have e0 : ∀ i, μ u (b0 i) = l (b0 i) • u := fun i => by
      have := hu _ (List.mem_append_left _ (List.mem_ofFn.2 ⟨i, rfl⟩))
      simpa [sub_eq_zero] using this
    have e1 : ∀ i, μ u (b1 i) = 0 := fun i => hu _ (List.mem_append_right _ (List.mem_ofFn.2 ⟨i, rfl⟩))
    have hy0' : μ u y0 = l ⟨y0, hy0⟩ • u := by
      have := b0.sum_repr ⟨y0, hy0⟩
      have hc := congrArg (fun t : G.part 0 => μ u t) this
      simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul, e0] at hc
      rw [← hc]
      conv_rhs => rw [← this, map_sum]
      simp only [map_smul, smul_eq_mul, Finset.sum_smul, smul_smul]
    have hy1' : μ u y1 = 0 := by
      have := b1.sum_repr ⟨y1, hy1⟩
      have hc := congrArg (fun t : G.part 1 => μ u t) this
      simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul, e1, smul_zero,
        Finset.sum_const_zero] at hc
      exact hc.symm
    rw [map_add, hy0', hy1', add_zero, map_add, lext_odd l hy1, add_zero]
    have := lext_even (G := G) l ⟨y0, hy0⟩
    simp only at this; rw [this]
  by_cases hz0 : w0 = 0
  · subst hz0
    have hw1 : w1 ≠ 0 := by simpa using hw0
    exact ⟨w1, hw1l, hw1, ⟨1, h1⟩, heig w1 fun T hT => (hcomp T hT).2⟩
  · exact ⟨w0, hw0l, hz0, ⟨0, h0⟩, heig w0 fun T hT => (hcomp T hT).1⟩

include h in
/-- Lemma `lem:snil`, last claim: `𝔄` is right nilpotent iff all roots are zero -/
theorem lem_snil_rnil : IsRightNil μ ↔ ∀ l : Module.Dual K (G.part 0), prsD μ (G.part 0) l ≠ ⊥ → l = 0 := by
  have hP := pcomm_even h
  rw [lem_rnil_super G (fun i j x y hx hy => by rw [sgn_comm]; exact lem_sop h hy hx)]
  constructor
  · intro hn l hl
    have h0 : prsD μ (G.part 0) 0 = ⊤ := eq_top_iff.2 fun x _ => mem_prs.2 fun p => by
      obtain ⟨k, hk⟩ := hn p p.2
      exact ⟨k, by simp [hk]⟩
    by_contra hne
    apply hl
    have : Disjoint (prsD μ (G.part 0) l) (prsD μ (G.part 0) 0) := (prs_decomp hP).2.1.pairwiseDisjoint hne
    rw [h0, disjoint_top] at this
    exact this
  · intro hz x hx
    have h0 : prsD μ (G.part 0) 0 = ⊤ := by
      rw [eq_top_iff, ← (prs_decomp hP).1]
      refine iSup_le fun l => ?_
      by_cases hl : prsD μ (G.part 0) l = ⊥
      · rw [hl]; exact bot_le
      · rw [hz l hl]
    refine ⟨maxGenEigenspaceIndex (R μ x) 0, LinearMap.ext fun v => ?_⟩
    have hv : v ∈ prs μ (G.part 0) (0 : Module.Dual K (G.part 0)) :=
      (h0 ▸ Submodule.mem_top : v ∈ prsD μ (G.part 0) 0)
    have := (Submodule.mem_iInf _).1 hv ⟨x, hx⟩
    simpa using pow_index_eq_zero (R μ x) (by simpa using this)

end snil

end DNov
