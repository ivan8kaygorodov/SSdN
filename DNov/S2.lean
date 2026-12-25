import DNov.Basic

/-!
# §1.2: the algebras `𝐒₂` and `𝐍(𝓕, d)`

* `NF F d` — `𝐍(𝓕,d)` on `𝓕 × 𝓕`: `(α,β)(γ,ε) = (dβε, αε)` (eq:NF), for a commutative
  `K`-algebra `𝓕`;
* `simple_comm_assoc_unital` — the text before Lemma `lem:NF`: a simple commutative associative
  algebra has an identity and all nonzero elements are invertible;
* `lem_NF_A`, `lem_NF_B` — Lemma `lem:NF`;
* `S2` — `𝐒₂` in the basis `e₊ = (1,0)`, `e₋ = (0,1)`; `prop_S2_*` — Proposition `prop:S2`.
-/

set_option linter.unusedSectionVars false

namespace DNov

open Module

variable {K : Type*} [Field K]

section NF

variable (F : Type*) [CommRing F] [Algebra K F]

/-- `𝐍(𝓕, d)` -/
def NF (d : F) : Mult K (F × F) :=
  LinearMap.mk₂ K (fun x y => (d * x.2 * y.2, x.1 * y.2))
    (by intro a b c; ext <;> simp <;> ring)
    (by intro r a b; ext <;> simp [Algebra.smul_def] <;> ring)
    (by intro a b c; ext <;> simp <;> ring)
    (by intro r a b; ext <;> simp [Algebra.smul_def] <;> ring)

variable {F}

@[simp] lemma NF_apply (d : F) (x y : F × F) : NF (K := K) F d x y = (d * x.2 * y.2, x.1 * y.2) := rfl

/-- Lemma `lem:NF` (A): `𝐍(𝓕,d)` is anti-Novikov -/
theorem lem_NF_A (d : F) : IsDNov (-1 : K) (NF (K := K) F d) := by
  refine ⟨fun x y z => ?_, fun x y z => ?_⟩ <;> ext <;> simp [Algebra.smul_def] <;> ring

/-- Lemma `lem:NF` (B): for a field `𝓕` and `d ≠ 0`, `𝐍(𝓕,d)` is simple and not commutative -/
theorem lem_NF_B {F : Type*} [Field F] [Algebra K F] {d : F} (hd : d ≠ 0) :
    IsSimple (NF (K := K) F d) ∧ ∃ x y, NF (K := K) F d x y ≠ NF (K := K) F d y x := by
  have hnc : NF (K := K) F d (1, 0) (0, 1) ≠ NF (K := K) F d (0, 1) (1, 0) := by simp
  refine ⟨⟨fun h => hnc (by rw [h]; rfl), fun J hJ => ?_⟩, _, _, hnc⟩
  by_cases h0 : J = ⊥
  · exact Or.inl h0
  right
  obtain ⟨⟨a, b⟩, hm, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
  -- from `(α,β) ∈ J` with `β ≠ 0` get everything
  have key : ∀ a b : F, (a, b) ∈ J → b ≠ 0 → J = ⊤ := by
    intro a b hab hb
    have h1 : ∀ g : F, ((0 : F), g) ∈ J := fun g => by
      have := (hJ (g * b⁻¹, 0) (a, b) hab).1
      simpa [hb] using this
    have h2 : ∀ g : F, (g, (0 : F)) ∈ J := fun g => by
      have := (hJ (0, 1) (0, g * d⁻¹) (h1 _)).2
      rw [NF_apply] at this
      simpa [show d * (g * d⁻¹) = g by field_simp] using this
    refine eq_top_iff.2 fun ⟨u, v⟩ _ => ?_
    have := J.add_mem (h2 u) (h1 v)
    simpa using this
  by_cases hb : b = 0
  · subst hb
    have ha : a ≠ 0 := fun h => hne (by simp [h])
    have h := (hJ (0, a⁻¹) (a, 0) hm).2
    rw [NF_apply] at h
    exact key _ _ h (by simp [ha])
  · exact key a b hm hb

end NF

/-- the text before `lem:NF`: a simple commutative associative algebra has an identity element and
its nonzero elements are invertible -/
theorem simple_comm_assoc_unital {V : Type*} [AddCommGroup V] [Module K V] {μ : Mult K V}
    (hS : IsSimple μ) (hc : ∀ x y, μ x y = μ y x) (ha : ∀ x y z, μ (μ x y) z = μ x (μ y z)) :
    ∃ e : V, (∀ x, μ e x = x) ∧ ∀ a, a ≠ 0 → ∃ b, μ a b = e := by
  -- `a𝓕` is an ideal
  have hid : ∀ a, IsIdeal μ (LinearMap.range (μ a)) := by
    intro a x y ⟨t, ht⟩
    subst ht
    refine ⟨⟨μ x t, by rw [← ha, hc a x, ha]⟩, ⟨μ t x, by rw [ha]⟩⟩
  have htop : ∀ a, a ≠ 0 → LinearMap.range (μ a) = ⊤ := by
    intro a ha0
    rcases hS.2 _ (hid a) with h | h
    · exfalso
      -- `K a` is an ideal with zero multiplication
      have hz : ∀ x, μ a x = 0 := fun x => by
        have : μ a x ∈ LinearMap.range (μ a) := ⟨x, rfl⟩
        rwa [h, Submodule.mem_bot] at this
      have hI : IsIdeal μ (K ∙ a) := by
        intro x y hy
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
        simp [hz, hc x a]
      rcases hS.2 _ hI with h' | h'
      · exact ha0 (by simpa using (Submodule.span_singleton_eq_bot.1 h'))
      · apply hS.1
        ext x y
        have hx : x ∈ K ∙ a := h' ▸ Submodule.mem_top
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
        simp [hz]
    · exact h
  obtain ⟨a0, ha0⟩ : ∃ a : V, a ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hS.1 (by ext x y; simp [hcon x])
  obtain ⟨e, he⟩ : ∃ e, μ a0 e = a0 := by
    have : a0 ∈ LinearMap.range (μ a0) := by rw [htop a0 ha0]; trivial
    exact this
  have hunit : ∀ x, μ e x = x := by
    intro x
    have : x ∈ LinearMap.range (μ a0) := by rw [htop a0 ha0]; trivial
    obtain ⟨c, rfl⟩ := this
    rw [hc e, ha, hc c e, ← ha, he]
  refine ⟨e, hunit, fun a ha' => ?_⟩
  have : e ∈ LinearMap.range (μ a) := by rw [htop a ha']; trivial
  exact this

/-! ## `𝐒₂` -/

/-- `𝐒₂` on `K × K`, `(a,b) = a e₊ + b e₋`: `x y = (a(c+d), −b(c+d))` -/
def S2 : Mult K (K × K) :=
  LinearMap.mk₂ K (fun x y => (x.1 * (y.1 + y.2), -(x.2 * (y.1 + y.2))))
    (by intro a b c; ext <;> simp <;> ring)
    (by intro r a b; ext <;> simp <;> ring)
    (by intro a b c; ext <;> simp <;> ring)
    (by intro r a b; ext <;> simp <;> ring)

@[simp] lemma S2_apply (x y : K × K) :
    S2 (K := K) x y = (x.1 * (y.1 + y.2), -(x.2 * (y.1 + y.2))) := rfl

/-- the multiplication table -/
lemma S2_table : S2 (K := K) (1, 0) (1, 0) = (1, 0) ∧ S2 (K := K) (1, 0) (0, 1) = (1, 0) ∧
    S2 (K := K) (0, 1) (1, 0) = -(0, 1) ∧ S2 (K := K) (0, 1) (0, 1) = -(0, 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext <;> simp

/-- Proposition `prop:S2` (C): `𝐒₂` is `δ`-Novikov iff `δ = −1` -/
theorem prop_S2_C (δ : K) : IsDNov δ (S2 (K := K)) ↔ δ = -1 := by
  constructor
  · intro h
    have := congrArg Prod.fst (h.1 (1, 0) (0, 1) (1, 0))
    simp at this
    linear_combination this / 2 - this / 2 + this / 2 - this / 2 + this
  · rintro rfl
    refine ⟨fun x y z => ?_, fun x y z => ?_⟩ <;> ext <;> simp <;> ring

section S2props

variable [CharZero K]

/-- `S2 → 𝐍(K,1)`, `a e₊ + b e₋ ↦ (a − b, a + b)` (i.e. `α e₁ + β e₂ ↦ (α, β)`) -/
def S2toN : (K × K) ≃ₗ[K] (K × K) :=
  LinearEquiv.ofLinearMap
    (LinearMap.prod (LinearMap.fst K K K - LinearMap.snd K K K) (LinearMap.fst K K K + LinearMap.snd K K K))
    ((2 : K)⁻¹ • LinearMap.prod (LinearMap.fst K K K + LinearMap.snd K K K)
      (LinearMap.snd K K K - LinearMap.fst K K K))
    (by ext <;> simp <;> field_simp <;> ring) (by ext <;> simp <;> field_simp <;> ring)

/-- Proposition `prop:S2` (A): `𝐒₂ ≅ 𝐍(K, 1)` via the basis `e₁ = (e₊−e₋)/2`, `e₂ = (e₊+e₋)/2` -/
theorem prop_S2_A : Isom (S2 (K := K)) (NF (K := K) K 1) :=
  ⟨⟨S2toN, fun x y => by ext <;> simp [S2toN] <;> ring⟩⟩

/-- the multiplication table in the basis `e₁, e₂` -/
lemma prop_S2_A_table :
    let e1 : K × K := ((2 : K)⁻¹, -(2 : K)⁻¹); let e2 : K × K := ((2 : K)⁻¹, (2 : K)⁻¹)
    S2 e1 e2 = e2 ∧ S2 e2 e2 = e1 ∧ S2 e1 e1 = 0 ∧ S2 e2 e1 = 0 := by
  intro e1 e2
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext <;> simp [e1, e2] <;> field_simp <;> ring

/-- Proposition `prop:S2` (A), last part: `𝐍(K,d) ≅ 𝐍(K,1)` when `d = s²`, `s ≠ 0`
(over `ℂ` every `d ≠ 0` is a square) -/
theorem prop_S2_A_d {d s : K} (hs : s ≠ 0) (hd : d = s ^ 2) :
    Isom (NF (K := K) K d) (NF (K := K) K 1) :=
  ⟨⟨LinearEquiv.ofLinearMap (LinearMap.prod (LinearMap.fst K K K) (s • LinearMap.snd K K K))
      (LinearMap.prod (LinearMap.fst K K K) (s⁻¹ • LinearMap.snd K K K))
      (by ext <;> simp [hs]) (by ext <;> simp [hs]),
    fun x y => by ext <;> simp [hd] <;> ring⟩⟩

lemma end_decomp (f : Module.End K (K × K)) (x : K × K) :
    f x = x.1 • f (1, 0) + x.2 • f (0, 1) := by
  rw [← map_smul, ← map_smul, ← map_add]; congr 1; ext <;> simp

/-- Proposition `prop:S2` (B): `Der(𝐒₂) = 0` -/
theorem prop_S2_B_der (D : Module.End K (K × K)) (hD : IsDer (S2 (K := K)) D) : D = 0 := by
  set p := (D (1, 0)).1; set q := (D (1, 0)).2; set r := (D (0, 1)).1; set u := (D (0, 1)).2
  have h1 := hD (1, 0) (1, 0); have h2 := hD (1, 0) (0, 1)
  have h3 := hD (0, 1) (1, 0); have h4 := hD (0, 1) (0, 1)
  have e : ∀ x : K × K, D x = (x.1 * p + x.2 * r, x.1 * q + x.2 * u) := fun x => by
    rw [end_decomp D x]; ext <;> simp [p, q, r, u]
  simp only [e, S2_apply, Prod.ext_iff, Prod.fst_add, Prod.snd_add] at h1 h2 h3 h4
  norm_num at h1 h2 h3 h4
  have h2ne : (2 : K) ≠ 0 := two_ne_zero
  have hq : q = 0 := by
    have : 2 * q = 0 := by linear_combination h1.2
    simpa [h2ne] using this
  have hp : p = 0 := by linear_combination h1.1 - hq
  have hr : r = 0 := by
    have : 2 * r = 0 := by linear_combination -h3.1
    simpa [h2ne] using this
  have hu : u = 0 := by linear_combination h2.1 - hr
  ext x <;> simp [e, hp, hq, hr, hu]

/-- the automorphism `σ(e₊) = −e₋`, `σ(e₋) = −e₊` -/
def sigma : (K × K) ≃ₗ[K] (K × K) :=
  LinearEquiv.ofLinearMap (LinearMap.prod (-LinearMap.snd K K K) (-LinearMap.fst K K K))
    (LinearMap.prod (-LinearMap.snd K K K) (-LinearMap.fst K K K))
    (by ext <;> simp) (by ext <;> simp)

lemma sigma_aut (x y : K × K) : sigma (S2 (K := K) x y) = S2 (sigma x) (sigma y) := by
  ext <;> simp [sigma] <;> ring

/-- Proposition `prop:S2` (B): `Aut(𝐒₂) = {id, σ}` -/
theorem prop_S2_B_aut (φ : MIso (S2 (K := K)) (S2 (K := K))) :
    (φ.e : (K × K) → (K × K)) = id ∨ (φ.e : (K × K) → (K × K)) = sigma := by
  set f : Module.End K (K × K) := φ.e.toLinearMap
  set p := (f (1, 0)).1; set q := (f (1, 0)).2; set r := (f (0, 1)).1; set u := (f (0, 1)).2
  have e : ∀ x : K × K, φ.e x = (x.1 * p + x.2 * r, x.1 * q + x.2 * u) := fun x => by
    change f x = _
    rw [end_decomp f x]; ext <;> simp [p, q, r, u]
  have h1 := φ.map_mul (1, 0) (1, 0); have h2 := φ.map_mul (1, 0) (0, 1)
  have h3 := φ.map_mul (0, 1) (1, 0); have h4 := φ.map_mul (0, 1) (0, 1)
  simp only [e, S2_apply, Prod.mk.injEq] at h1 h2 h3 h4
  norm_num at h1 h2 h3 h4
  have h10 : φ.e (1, 0) ≠ 0 := fun h => by
    have := φ.e.injective (a₁ := (1, 0)) (a₂ := 0) (by rw [h, map_zero])
    simp at this
  have hfun : ∀ a b c d' : K, p = a → q = b → r = c → u = d' →
      ∀ x : K × K, φ.e x = (x.1 * a + x.2 * c, x.1 * b + x.2 * d') := by
    intro a b c d' ha hb hc hd x; rw [e, ha, hb, hc, hd]
  have h2ne : (2 : K) ≠ 0 := two_ne_zero
  by_cases hp : p = 0
  · have hq : q = -1 := by
      have hq0 : q ≠ 0 := fun hq0 => h10 (by rw [e]; simp [hp, hq0])
      have : q * (q + 1) = 0 := by linear_combination h1.2 - q * hp
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h hq0
      · linear_combination h
    have hu : u = 0 := by
      have : 2 * u = 0 := by linear_combination h3.2 + u * hp + u * hq
      simpa [h2ne] using this
    have hr : r = -1 := by linear_combination -h2.2 + (1 + r + u) * hq - hu
    right; funext x; rw [hfun 0 (-1) (-1) 0 hp hq hr hu x]; ext <;> simp [sigma]
  · have ht : p + q = 1 := by
      have : p * (p + q - 1) = 0 := by linear_combination (-1 : K) * h1.1
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h hp
      · linear_combination h
    have hq : q = 0 := by
      have : 2 * q = 0 := by linear_combination h1.2 - q * ht
      simpa [h2ne] using this
    have hp1 : p = 1 := by linear_combination ht - hq
    have hr : r = 0 := by
      have : 2 * r = 0 := by linear_combination -h3.1 - r * ht
      simpa [h2ne] using this
    have hu : u = 1 := by linear_combination -h2.1 - (r + u - 1) * hp1 - hr
    left; funext x; rw [hfun 1 0 0 1 hp1 hq hr hu x]; ext <;> simp

/-- Proposition `prop:S2` (D): `[e₊, e₋] = e₊ + e₋` (the two-dimensional non-abelian Lie algebra) -/
theorem prop_S2_D : S2 (K := K) (1, 0) (0, 1) - S2 (0, 1) (1, 0) = (1, 0) + (0, 1) := by
  ext <;> simp

/-- Proposition `prop:S2` (E): the nonzero idempotents of `𝐒₂` are `e₊` and `−e₋` -/
theorem prop_S2_E (x : K × K) : (x ≠ 0 ∧ S2 x x = x) ↔ x = (1, 0) ∨ x = (0, -1) := by
  obtain ⟨a, b⟩ := x
  have h2ne : (2 : K) ≠ 0 := two_ne_zero
  constructor
  · rintro ⟨hne, h⟩
    simp only [S2_apply, Prod.mk.injEq] at h
    by_cases ha : a = 0
    · subst ha
      have hb : b ≠ 0 := fun hb => hne (by simp [hb])
      have : b * (b + 1) = 0 := by linear_combination -h.2
      rcases mul_eq_zero.1 this with h' | h'
      · exact absurd h' hb
      · right; ext <;> simp; linear_combination h'
    · have hab : a + b = 1 := by
        have : a * (a + b - 1) = 0 := by linear_combination h.1
        rcases mul_eq_zero.1 this with h' | h'
        · exact absurd h' ha
        · linear_combination h'
      have hb : b = 0 := by
        have : 2 * b = 0 := by linear_combination -h.2 - b * hab
        simpa [h2ne] using this
      left; ext <;> simp [hb]; linear_combination hab - hb
  · rintro (h | h) <;> simp only [Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl⟩ := h <;>
      refine ⟨by simp, ?_⟩ <;> ext <;> simp

/-- Remark `rem:copies` (A): `𝐍₁₂` of [k25] (`e₁e₁=e₁, e₁e₂=−e₁, e₂e₁=−e₂, e₂e₂=e₂`) is `𝐒₂`
(`e₊ ↦ e₁`, `e₋ ↦ −e₂`) -/
def N12k : Mult K (K × K) :=
  LinearMap.mk₂ K (fun x y => (x.1 * (y.1 - y.2), -(x.2 * (y.1 - y.2))))
    (by intro a b c; ext <;> simp <;> ring) (by intro r a b; ext <;> simp <;> ring)
    (by intro a b c; ext <;> simp <;> ring) (by intro r a b; ext <;> simp <;> ring)

theorem rem_copies_A : Isom (S2 (K := K)) (N12k (K := K)) :=
  ⟨⟨LinearEquiv.ofLinearMap (LinearMap.prod (LinearMap.fst K K K) (-LinearMap.snd K K K))
      (LinearMap.prod (LinearMap.fst K K K) (-LinearMap.snd K K K))
      (by ext <;> simp) (by ext <;> simp),
    fun x y => by ext <;> simp [N12k] <;> ring⟩⟩

/-- Remark `rem:lb`: the algebra `(A1)` of [lb22] (`e₁e₁ = −e₂`, `e₂e₁ = −e₁`) is anti-Novikov and
isomorphic to `𝐒₂` (`f₊ = e₁ − e₂`, `f₋ = e₁ + e₂`), hence simple -/
def A1 : Mult K (K × K) :=
  LinearMap.mk₂ K (fun x y => (-(x.2 * y.1), -(x.1 * y.1)))
    (by intro a b c; ext <;> simp <;> ring) (by intro r a b; ext <;> simp <;> ring)
    (by intro a b c; ext <;> simp <;> ring) (by intro r a b; ext <;> simp <;> ring)

theorem rem_lb_iso : Isom (S2 (K := K)) (A1 (K := K)) :=
  ⟨⟨LinearEquiv.ofLinearMap
      (LinearMap.prod (LinearMap.fst K K K + LinearMap.snd K K K)
        (LinearMap.snd K K K - LinearMap.fst K K K))
      ((2 : K)⁻¹ • LinearMap.prod (LinearMap.fst K K K - LinearMap.snd K K K)
        (LinearMap.fst K K K + LinearMap.snd K K K))
      (by ext <;> simp <;> field_simp <;> ring) (by ext <;> simp <;> field_simp <;> ring),
    fun x y => by ext <;> simp [A1] <;> ring⟩⟩

theorem rem_lb_anov : IsDNov (-1 : K) (A1 (K := K)) := by
  refine ⟨fun x y z => ?_, fun x y z => ?_⟩ <;> ext <;> simp [A1] <;> ring

end S2props

end DNov
