/-
# BV para μ, parte 5: do resíduo qualquer aos caracteres primitivos   (15/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 15/12/2026: "BVMoebius é teorema de Murty–Vatwani (Prop. 3), mas não está formalizado
  aqui. faça". Quinto passo: a soma de μ numa progressão n ≡ a (mod q), com a qualquer (não
  necessariamente coprimo com q), escrita por somas Ts sobre caracteres primitivos.

DEFINIÇÕES
  liftPrim χ h = o caráter primitivo de χ, visto no nível d (h : condutor de χ = d).

O QUE ESTÁ PROVADO (com as hipóteses escritas em cada enunciado)
  * `sum_divisors_reindex` : Σ_{q≤Q} Σ_{e|q} g(e, q/e) = Σ_{e≤Q} Σ_{k≤Q/e} g(e, k).
  * `sum_hyperbola_swap` : Σ_{r≤R} Σ_{j≤R/r} f(r, j) = Σ_{j≤R} Σ_{r≤R/j} f(r, j).
  * `prog_le_chars` : para q ≥ 1, com e = mdc(a mod q, q) e k = q/e,
      |Σ_{n≤t, n≡a (q)} μ(n)| ≤ φ(k)⁻¹ Σ_{χ mod k} ‖Ts q χ (t/e)‖.
  * `Ts_primitive`, `Ts_mul_level`, `Ts_liftPrim` : Ts não muda ao trocar χ pelo primitivo
    associado, e Ts (r·s) ψ = Ts s ψ para ψ módulo r.
  * `sum_Ts_prim_le` : Σ_{χ mod k} ‖Ts s χ* X‖ ≤ Σ_{r|k} Σ_{ψ primitivo mod r} ‖Ts s ψ X‖.
  * `prog_le_prim` : para q ≥ 1,
      |Σ_{n≤t, n≡a (q)} μ(n)| ≤ Σ_{e|q} φ(q/e)⁻¹ Σ_{r|q/e} Σ_{ψ primitivo mod r} ‖Ts (q/r) ψ (t/e)‖.

HIPÓTESES (não provadas aqui)
  * nenhuma.

DE ONDE VÊM AS HIPÓTESES
  * A ortogonalidade dos caracteres é `DirichletCharacter.sum_char_inv_mul_char_eq` (Mathlib).
    `liftPrim`, `liftPrim_isPrimitive`, `liftPrim_inj` e o argumento de `sum_Ts_prim_le` copiam
    provas privadas da PaperLib (Sieve/FullBombieriVinogradov, google-deepmind/formal-papers,
    commit 73c76b4, Apache-2.0), com ψ(y, χ) trocado por Ts.
-/
import HBVBase
import Mathlib.Tactic

open Finset DirichletCharacter ArithmeticFunction

namespace BVMu

/-! ## 1. Reindexações das somas sobre divisores -/

/-- `Σ_{q ≤ Q} Σ_{e | q} g(e, q/e) = Σ_{e ≤ Q} Σ_{k ≤ Q/e} g(e, k)`. -/
lemma sum_divisors_reindex {M : Type*} [AddCommMonoid M] (Q : ℕ) (g : ℕ → ℕ → M) :
    ∑ q ∈ Icc 1 Q, ∑ e ∈ q.divisors, g e (q / e) =
      ∑ e ∈ Icc 1 Q, ∑ k ∈ Icc 1 (Q / e), g e k := by
  have h : ∀ q e, q ∈ Icc 1 Q ∧ e ∈ q.divisors ↔
      q ∈ (Icc 1 Q).filter (e ∣ ·) ∧ e ∈ Icc 1 Q := by
    intro q e
    simp only [mem_Icc, Nat.mem_divisors, mem_filter]
    constructor
    · rintro ⟨⟨hq1, hqQ⟩, hdvd, -⟩
      have he : 0 < e := Nat.pos_of_dvd_of_pos hdvd hq1
      exact ⟨⟨⟨hq1, hqQ⟩, hdvd⟩, he, (Nat.le_of_dvd hq1 hdvd).trans hqQ⟩
    · rintro ⟨⟨⟨hq1, hqQ⟩, hdvd⟩, -, -⟩
      exact ⟨⟨hq1, hqQ⟩, hdvd, by omega⟩
  rw [Finset.sum_comm' h]
  refine Finset.sum_congr rfl fun e he => ?_
  have he0 : 0 < e := (mem_Icc.mp he).1
  rw [sum_Icc_filter_dvd he0 Q (fun q => g e (q / e))]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Nat.mul_div_cancel_left k he0]

/-- Troca hiperbólica: `Σ_{r ≤ R} Σ_{j ≤ R/r} f = Σ_{j ≤ R} Σ_{r ≤ R/j} f`. -/
lemma sum_hyperbola_swap {M : Type*} [AddCommMonoid M] (R : ℕ) (f : ℕ → ℕ → M) :
    ∑ r ∈ Icc 1 R, ∑ j ∈ Icc 1 (R / r), f r j = ∑ j ∈ Icc 1 R, ∑ r ∈ Icc 1 (R / j), f r j := by
  have h : ∀ r j, r ∈ Icc 1 R ∧ j ∈ Icc 1 (R / r) ↔ r ∈ Icc 1 (R / j) ∧ j ∈ Icc 1 R := by
    intro r j
    simp only [mem_Icc]
    constructor
    · rintro ⟨⟨hr1, hrR⟩, hj1, hjR⟩
      have hjr : j * r ≤ R := (Nat.le_div_iff_mul_le hr1).mp hjR
      exact ⟨⟨hr1, (Nat.le_div_iff_mul_le hj1).mpr (by linarith [mul_comm r j])⟩, hj1,
        (Nat.le_mul_of_pos_right j hr1).trans hjr⟩
    · rintro ⟨⟨hr1, hrR⟩, hj1, hjR⟩
      have hrj : r * j ≤ R := (Nat.le_div_iff_mul_le hj1).mp hrR
      exact ⟨⟨hr1, (Nat.le_mul_of_pos_right r hj1).trans hrj⟩, hj1,
        (Nat.le_div_iff_mul_le hr1).mpr (by linarith [mul_comm r j])⟩
  exact Finset.sum_comm' h

/-! ## 2. Do resíduo qualquer aos caracteres -/

lemma moebius_mul_eq {e m : ℕ} :
    (moebius (e * m) : ℝ) = if Nat.Coprime e m then (moebius e : ℝ) * moebius m else 0 := by
  by_cases h : Nat.Coprime e m
  · rw [ite_eq_left h, isMultiplicative_moebius.map_mul_of_coprime h]; push_cast; ring
  · rw [ite_eq_right h]
    have hsq : ¬ Squarefree (e * m) := fun hs => h (Nat.squarefree_mul_iff.mp hs).1
    rw [moebius_eq_zero_of_not_squarefree hsq]; simp

/-- **Resíduo qualquer → caracteres**: para `q ≥ 1`, com `e = mdc(a mod q, q)` e `k = q/e`,
`|Σ_{n ≤ t, n ≡ a (q)} μ(n)| ≤ φ(k)⁻¹ Σ_{χ mod k} ‖Ts q χ (t/e)‖`. -/
theorem prog_le_chars {q : ℕ} (hq : 1 ≤ q) (a t : ℕ) :
    |∑ n ∈ (Icc 1 t).filter (fun n => n % q = a % q), (moebius n : ℝ)| ≤
      ((q / Nat.gcd (a % q) q).totient : ℝ)⁻¹ *
        ∑ χ : DirichletCharacter ℂ (q / Nat.gcd (a % q) q),
          ‖Ts q χ ((t / Nat.gcd (a % q) q : ℕ) : ℝ)‖ := by
  set a' := a % q with ha'
  set e := Nat.gcd a' q with he
  set k := q / e with hk
  set b := a' / e with hb
  have he0 : 0 < e := Nat.gcd_pos_of_pos_right _ hq
  have heq : e ∣ q := Nat.gcd_dvd_right a' q
  have hea : e ∣ a' := Nat.gcd_dvd_left a' q
  have hqe : q = e * k := (Nat.mul_div_cancel' heq).symm
  have hae : a' = e * b := (Nat.mul_div_cancel' hea).symm
  have hk0 : 0 < k := Nat.div_pos (Nat.le_of_dvd hq heq) he0
  have ha'q : a' < q := Nat.mod_lt a (by omega)
  have hbk : b < k := by
    by_contra h
    have : e * k ≤ e * b := Nat.mul_le_mul_left e (not_lt.mp h)
    omega
  have hcop_bk : Nat.Coprime b k := Nat.coprime_div_gcd_div_gcd he0
  have : NeZero k := ⟨hk0.ne'⟩
  -- passo 1: n = e·m
  have hstep1 : ∑ n ∈ (Icc 1 t).filter (fun n => n % q = a'), (moebius n : ℝ) =
      ∑ m ∈ Icc 1 (t / e), if m % k = b then (moebius (e * m) : ℝ) else 0 := by
    have hsub : (Icc 1 t).filter (fun n => n % q = a') =
        ((Icc 1 t).filter (e ∣ ·)).filter (fun n => n % q = a') := by
      ext n
      simp only [mem_filter]
      constructor
      · rintro ⟨hn, hmod⟩
        refine ⟨⟨hn, ?_⟩, hmod⟩
        have h1 : q * (n / q) + a' = n := by rw [← hmod]; exact Nat.div_add_mod n q
        rw [← h1]
        exact Nat.dvd_add (Dvd.dvd.mul_right heq _) hea
      · rintro ⟨⟨hn, -⟩, hmod⟩; exact ⟨hn, hmod⟩
    rw [hsub, Finset.sum_filter, sum_Icc_filter_dvd he0 t
      (fun n => if n % q = a' then (moebius n : ℝ) else 0)]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hmod : (e * m) % q = a' ↔ m % k = b := by
      rw [hqe, Nat.mul_mod_mul_left, hae]
      exact ⟨fun h => Nat.eq_of_mul_eq_mul_left he0 h, fun h => by rw [h]⟩
    by_cases hm : m % k = b
    · rw [ite_eq_left (hmod.mpr hm), ite_eq_left hm]
    · rw [ite_eq_right (fun h => hm (hmod.mp h)), ite_eq_right hm]
  -- passo 2: μ(e m) = μ(e)·μ(m)·[mdc(m, q) = 1] quando m ≡ b (k)
  have hstep2 : ∀ m, m % k = b →
      (moebius (e * m) : ℝ) = (moebius e : ℝ) * (if Nat.Coprime m q then (moebius m : ℝ) else 0) := by
    intro m hm
    have hmk : Nat.Coprime m k := by
      have h1 : Nat.gcd k m = Nat.gcd (m % k) k := Nat.gcd_rec k m
      rw [Nat.Coprime, Nat.gcd_comm, h1, hm]; exact hcop_bk
    rw [moebius_mul_eq]
    by_cases hc : Nat.Coprime e m
    · have hmq : Nat.Coprime m q := by
        rw [hqe]; exact Nat.Coprime.mul_right hc.symm hmk
      rw [ite_eq_left hc, ite_eq_left hmq]
    · have hmq : ¬ Nat.Coprime m q := fun h =>
        hc (Nat.Coprime.coprime_dvd_right heq h).symm
      rw [ite_eq_right hc, ite_eq_right hmq, mul_zero]
  -- passo 3: a ortogonalidade módulo k
  set X : ℕ := t / e with hX
  have hstep3 : ((∑ m ∈ Icc 1 X, if m % k = b then
        (if Nat.Coprime m q then (moebius m : ℝ) else 0) else 0 : ℝ) : ℂ) =
      (k.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ k, χ ((b : ZMod k)⁻¹) * Ts q χ X := by
    have hbunit : IsUnit (b : ZMod k) := (ZMod.isUnit_iff_coprime b k).mpr hcop_bk
    have htot : (k.totient : ℂ) ≠ 0 := by
      exact_mod_cast (Nat.totient_pos.mpr hk0).ne'
    have hRHS : (k.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ k, χ ((b : ZMod k)⁻¹) * Ts q χ X =
        ∑ m ∈ Icc 1 X, (k.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ k,
          χ ((b : ZMod k)⁻¹) * ((moebius m : ℂ) * fT q χ m) := by
      have h1 : ∀ χ : DirichletCharacter ℂ k, χ ((b : ZMod k)⁻¹) * Ts q χ X =
          ∑ m ∈ Icc 1 X, χ ((b : ZMod k)⁻¹) * ((moebius m : ℂ) * fT q χ m) := fun χ => by
        unfold Ts; rw [Nat.floor_natCast, Finset.mul_sum]
      rw [Finset.sum_congr rfl fun χ _ => h1 χ, Finset.sum_comm, Finset.mul_sum]
    rw [hRHS, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    have horth : ∑ χ : DirichletCharacter ℂ k, χ ((b : ZMod k)⁻¹) * χ (m : ZMod k) =
        if (b : ZMod k) = (m : ZMod k) then (k.totient : ℂ) else 0 :=
      DirichletCharacter.sum_char_inv_mul_char_eq ℂ hbunit (m : ZMod k)
    have hbm : (b : ZMod k) = (m : ZMod k) ↔ m % k = b := by
      rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hbk]; exact eq_comm
    have hrearr : ∑ χ : DirichletCharacter ℂ k, χ ((b : ZMod k)⁻¹) *
        ((moebius m : ℂ) * fT q χ m) =
        (moebius m : ℂ) * cop q m * ∑ χ : DirichletCharacter ℂ k,
          χ ((b : ZMod k)⁻¹) * χ (m : ZMod k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun χ _ => ?_
      unfold fT; ring
    rw [hrearr, horth]
    unfold cop
    by_cases hm : m % k = b
    · rw [ite_eq_left hm, ite_eq_left (hbm.mpr hm)]
      by_cases hc : Nat.Coprime m q
      · rw [ite_eq_left hc, ite_eq_left hc]; field_simp; push_cast; ring
      · rw [ite_eq_right hc, ite_eq_right hc]; simp
    · rw [ite_eq_right hm, ite_eq_right (fun h => hm (hbm.mp h))]; simp
  -- conclusão
  have hLHS : ∑ n ∈ (Icc 1 t).filter (fun n => n % q = a % q), (moebius n : ℝ) =
      (moebius e : ℝ) * ∑ m ∈ Icc 1 X, if m % k = b then
        (if Nat.Coprime m q then (moebius m : ℝ) else 0) else 0 := by
    rw [← ha', hstep1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases hm : m % k = b
    · rw [ite_eq_left hm, ite_eq_left hm, hstep2 m hm]
    · rw [ite_eq_right hm, ite_eq_right hm, mul_zero]
  rw [hLHS, abs_mul]
  have hmu : |(moebius e : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
  have hnorm : |∑ m ∈ Icc 1 X, if m % k = b then
        (if Nat.Coprime m q then (moebius m : ℝ) else 0) else 0| ≤
      (k.totient : ℝ)⁻¹ * ∑ χ : DirichletCharacter ℂ k, ‖Ts q χ X‖ := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, hstep3, norm_mul, norm_inv, Complex.norm_natCast]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun χ _ => ?_))
      (by positivity)
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)
  calc |(moebius e : ℝ)| * |∑ m ∈ Icc 1 X, if m % k = b then
        (if Nat.Coprime m q then (moebius m : ℝ) else 0) else 0|
      ≤ 1 * ((k.totient : ℝ)⁻¹ * ∑ χ : DirichletCharacter ℂ k, ‖Ts q χ X‖) :=
        mul_le_mul hmu hnorm (abs_nonneg _) zero_le_one
    _ = _ := one_mul _

/-! ## 3. Do caráter ao primitivo -/

lemma Ts_primitive {q k : ℕ} (hkq : k ∣ q) (χ : DirichletCharacter ℂ k) (X : ℝ) :
    Ts q χ X = Ts q χ.primitiveCharacter X := by
  unfold Ts fT cop
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases hc : Nat.Coprime m q
  · have hmk : Nat.Coprime m k := Nat.Coprime.coprime_dvd_right hkq hc
    have hcop : IsCoprime (m : ℤ) (k : ℤ) := Nat.isCoprime_iff_coprime.mpr hmk
    rw [ite_eq_left hc]
    congr 2
    conv_lhs => rw [← χ.changeLevel_primitiveCharacter]
    rw [← Int.cast_natCast m, DirichletCharacter.changeLevel_eq_cast_of_dvd' _ _ hcop,
      Int.cast_natCast]
  · rw [ite_eq_right hc]; simp

lemma Ts_mul_level {r : ℕ} (s : ℕ) (ψ : DirichletCharacter ℂ r) (X : ℝ) :
    Ts (r * s) ψ X = Ts s ψ X := by
  unfold Ts fT cop
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases hmr : Nat.Coprime m r
  · have hiff : Nat.Coprime m (r * s) ↔ Nat.Coprime m s := by
      rw [Nat.coprime_mul_iff_right]; exact ⟨fun h => h.2, fun h => ⟨hmr, h⟩⟩
    by_cases hs : Nat.Coprime m s
    · rw [ite_eq_left (hiff.mpr hs), ite_eq_left hs]
    · rw [ite_eq_right (fun h => hs (hiff.mp h)), ite_eq_right hs]
  · have h0 : ψ (m : ZMod r) = 0 :=
      MulChar.map_nonunit ψ (fun h => hmr ((ZMod.isUnit_iff_coprime m r).mp h))
    simp [h0]

noncomputable def liftPrim {q d : ℕ} (χ : DirichletCharacter ℂ q) (h : χ.conductor = d) :
    DirichletCharacter ℂ d :=
  DirichletCharacter.changeLevel (dvd_of_eq h) χ.primitiveCharacter

lemma liftPrim_isPrimitive {q d : ℕ} (hd : 1 ≤ d) (χ : DirichletCharacter ℂ q)
    (h : χ.conductor = d) : (liftPrim χ h).IsPrimitive := by
  have hnd : NeZero d := ⟨by omega⟩
  rw [DirichletCharacter.isPrimitive_def, liftPrim, DirichletCharacter.conductor_changeLevel]
  exact ((DirichletCharacter.isPrimitive_def _).mp χ.primitiveCharacter_isPrimitive).trans h

lemma Ts_liftPrim {q d : ℕ} (hd : 1 ≤ d) (χ : DirichletCharacter ℂ q)
    (h : χ.conductor = d) (s : ℕ) (X : ℝ) :
    Ts s (liftPrim χ h) X = Ts s χ.primitiveCharacter X := by
  have hnd : NeZero d := ⟨by omega⟩
  have hnc : NeZero χ.conductor := ⟨by omega⟩
  unfold Ts fT
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  congr 2
  by_cases hcop : IsCoprime (n : ℤ) (d : ℤ)
  · rw [liftPrim, ← Int.cast_natCast n,
      DirichletCharacter.changeLevel_eq_cast_of_dvd' _ (dvd_of_eq h) hcop, Int.cast_natCast]
  · have hcop' : ¬ IsCoprime (n : ℤ) (χ.conductor : ℤ) := by rwa [h]
    rw [← Int.cast_natCast n, (DirichletCharacter.apply_eq_zero_iff (liftPrim χ h) (n : ℤ)).mpr
      hcop]
    rw [← Int.cast_natCast n, (DirichletCharacter.apply_eq_zero_iff χ.primitiveCharacter
      (n : ℤ)).mpr hcop']

lemma liftPrim_inj {q d : ℕ} (hq : 1 ≤ q) (hd_dvd : d ∣ q)
    {χ₁ χ₂ : DirichletCharacter ℂ q} (h₁ : χ₁.conductor = d) (h₂ : χ₂.conductor = d)
    (heq : liftPrim χ₁ h₁ = liftPrim χ₂ h₂) : χ₁ = χ₂ := by
  have hnq : NeZero q := ⟨by omega⟩
  have h_app := congr_arg (DirichletCharacter.changeLevel hd_dvd) heq
  dsimp only [liftPrim] at h_app
  rwa [← DirichletCharacter.changeLevel_trans, ← DirichletCharacter.changeLevel_trans,
    DirichletCharacter.changeLevel_primitiveCharacter,
    DirichletCharacter.changeLevel_primitiveCharacter] at h_app

/-- **Decomposição pelo condutor**:
`Σ_{χ mod k} ‖Ts s χ* X‖ ≤ Σ_{r | k} Σ_{ψ primitivo mod r} ‖Ts s ψ X‖`. -/
lemma sum_Ts_prim_le {k : ℕ} (hk : 1 ≤ k) (s : ℕ) (X : ℝ) :
    ∑ χ : DirichletCharacter ℂ k, ‖Ts s χ.primitiveCharacter X‖ ≤
      ∑ r ∈ k.divisors, ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter
        DirichletCharacter.IsPrimitive, ‖Ts s ψ X‖ := by
  classical
  have hnk : NeZero k := ⟨by omega⟩
  let fib (d : ℕ) : Finset (DirichletCharacter ℂ k) :=
    Finset.univ.filter (fun χ ↦ χ.conductor = d)
  have hcov : (Finset.univ : Finset (DirichletCharacter ℂ k)) ⊆ k.divisors.biUnion fib :=
    fun χ _ ↦ Finset.mem_biUnion.mpr ⟨χ.conductor,
      Nat.mem_divisors.mpr ⟨χ.conductor_dvd_level, by omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  have hdisj : ((k.divisors : Finset ℕ) : Set ℕ).PairwiseDisjoint fib :=
    fun d₁ _ d₂ _ hne ↦ Finset.disjoint_left.mpr fun χ h1 h2 ↦
      hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  calc ∑ χ : DirichletCharacter ℂ k, ‖Ts s χ.primitiveCharacter X‖
      ≤ ∑ d ∈ k.divisors, ∑ χ ∈ fib d, ‖Ts s χ.primitiveCharacter X‖ :=
        (Finset.sum_le_sum_of_subset_of_nonneg hcov fun _ _ _ ↦ norm_nonneg _).trans_eq
          (Finset.sum_biUnion hdisj)
    _ ≤ _ := by
        refine Finset.sum_le_sum fun d hd ↦ ?_
        have hd_dvd : d ∣ k := Nat.dvd_of_mem_divisors hd
        have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd
        let g (χ : DirichletCharacter ℂ k) : DirichletCharacter ℂ d :=
          if h : χ.conductor = d then liftPrim χ h else 1
        have hg_inj : Set.InjOn g (fib d) := fun χ₁ h₁ χ₂ h₂ heq ↦ by
          have h1c : χ₁.conductor = d := (Finset.mem_filter.mp h₁).2
          have h2c : χ₂.conductor = d := (Finset.mem_filter.mp h₂).2
          dsimp [g] at heq; simp only [h1c, h2c, ↓reduceDIte] at heq
          exact liftPrim_inj hk hd_dvd h1c h2c heq
        have hg_sub : (fib d).image g ⊆ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter
            DirichletCharacter.IsPrimitive := fun _ hmem ↦ by
          rcases Finset.mem_image.mp hmem with ⟨χ, hχ, rfl⟩
          have hc : χ.conductor = d := (Finset.mem_filter.mp hχ).2
          dsimp [g]; simp only [hc, ↓reduceDIte]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, liftPrim_isPrimitive hd1 χ hc⟩
        calc ∑ χ ∈ fib d, ‖Ts s χ.primitiveCharacter X‖
            = ∑ χ ∈ fib d, ‖Ts s (g χ) X‖ := Finset.sum_congr rfl fun χ hχ ↦ by
                have hc : χ.conductor = d := (Finset.mem_filter.mp hχ).2
                dsimp [g]; simp only [hc, ↓reduceDIte]
                rw [Ts_liftPrim hd1 χ hc]
          _ = ∑ ψ ∈ (fib d).image g, ‖Ts s ψ X‖ :=
              (Finset.sum_image (f := fun ψ ↦ ‖Ts s ψ X‖)
                fun χ₁ h₁ χ₂ h₂ h ↦ hg_inj h₁ h₂ h).symm
          _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hg_sub fun _ _ _ ↦ norm_nonneg _

/-- **Cota pontual da progressão** (resíduo qualquer): para `q ≥ 1`,
`|Σ_{n ≤ t, n ≡ a (q)} μ(n)| ≤ Σ_{e | q} φ(q/e)⁻¹ Σ_{r | q/e} Σ_{ψ prim. mod r} ‖Ts (q/r) ψ (t/e)‖`,
onde cada parcela usa o próprio `e`. -/
theorem prog_le_prim {q : ℕ} (hq : 1 ≤ q) (a t : ℕ) :
    |∑ n ∈ (Icc 1 t).filter (fun n => n % q = a % q), (moebius n : ℝ)| ≤
      ∑ e ∈ q.divisors, ((q / e).totient : ℝ)⁻¹ *
        ∑ r ∈ (q / e).divisors, ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter
          DirichletCharacter.IsPrimitive, ‖Ts (q / r) ψ ((t / e : ℕ) : ℝ)‖ := by
  set e₀ := Nat.gcd (a % q) q with he₀
  have he₀q : e₀ ∣ q := Nat.gcd_dvd_right _ _
  have he₀mem : e₀ ∈ q.divisors := Nat.mem_divisors.mpr ⟨he₀q, by omega⟩
  have hk1 : 1 ≤ q / e₀ :=
    Nat.div_pos (Nat.le_of_dvd hq he₀q) (Nat.gcd_pos_of_pos_right _ hq)
  have hterm : ∀ e ∈ q.divisors, 0 ≤ ((q / e).totient : ℝ)⁻¹ *
      ∑ r ∈ (q / e).divisors, ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter
        DirichletCharacter.IsPrimitive, ‖Ts (q / r) ψ ((t / e : ℕ) : ℝ)‖ := fun e _ =>
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      norm_nonneg _)
  refine (prog_le_chars hq a t).trans ?_
  refine le_trans ?_ (Finset.single_le_sum hterm he₀mem)
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hprim : ∀ χ : DirichletCharacter ℂ (q / e₀),
      ‖Ts q χ ((t / e₀ : ℕ) : ℝ)‖ = ‖Ts q χ.primitiveCharacter ((t / e₀ : ℕ) : ℝ)‖ :=
    fun χ => by rw [Ts_primitive (Nat.div_dvd_of_dvd he₀q)]
  rw [Finset.sum_congr rfl fun χ _ => hprim χ]
  refine (sum_Ts_prim_le hk1 q _).trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun r hr => Finset.sum_congr rfl fun ψ _ => ?_
  have hrq : r ∣ q := (Nat.dvd_of_mem_divisors hr).trans (Nat.div_dvd_of_dvd he₀q)
  conv_lhs => rw [← Nat.mul_div_cancel' hrq]
  rw [Ts_mul_level]

end BVMu

#print axioms BVMu.sum_divisors_reindex
#print axioms BVMu.sum_hyperbola_swap
#print axioms BVMu.prog_le_chars
#print axioms BVMu.sum_Ts_prim_le
#print axioms BVMu.prog_le_prim
