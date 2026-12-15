/-
# BV para μ, parte 6: a soma em q, reindexada por q = e·r·j   (15/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 15/12/2026: "BVMoebius é teorema de Murty–Vatwani (Prop. 3), mas não está formalizado
  aqui. faça". Sexto passo: juntar a cota pontual por q, a soma sobre os condutores e a
  reindexação q = e·r·j (e = mdc do resíduo, r = condutor).

DEFINIÇÕES
  G s ψ Z   = sup_{y∈[2,Z]} ‖Ts s ψ y‖.
  Vq Y q e  = φ(q/e)⁻¹ Σ_{r|q/e} Σ_{ψ primitivo mod r} G(q/r, ψ, Y/e).
  Scond s x R = Σ_{r≤R} φ(r)⁻¹ Σ_{ψ primitivo mod r} G(s, ψ, x).
  Vfun Y e k  = φ(k)⁻¹ Σ_{r|k} Σ_{ψ primitivo mod r} G(e·(k/r), ψ, Y/e).

O QUE ESTÁ PROVADO (com as hipóteses escritas em cada enunciado)
  * `prog_le_G` : para q ≥ 1 e t ≤ Y, |Σ_{n≤t, n≡a (q)} μ(n)| ≤ 1 + Σ_{e|q} Vq Y q e.
  * `exists_Scond_le` : para todo A > 0 existem X₅ ≥ e²⁰ e C₅ > 0 tais que, para x ≥ X₅,
      R ≤ √x/(log x)^{A+10}, s ≠ 0 com τ(s) ≤ x^{1/8}: Scond s x R ≤ C₅·x/(log x)^{A+2}.
  * `sum_V_le`, `Vq_eq`, `quoc_eq` : a reindexação e a troca hiperbólica, com
      φ(rj) ≥ φ(r)φ(j).
  * `sum_prog_le` : para t(q) ≤ Y,
      Σ_{q≤Q'} |Σ_{n≤t(q), n≡a(q) (q)} μ(n)| ≤ Q' + Σ_{e≤Q'} Σ_{j≤Q'/e} φ(j)⁻¹ Scond(e·j, Y/e, Q'/e/j).

HIPÓTESES (não provadas aqui)
  * nenhuma.

DE ONDE VÊM AS HIPÓTESES
  * Os condutores pequenos e grandes vêm de HBVPequeno e HBVGrande; a redução ao primitivo de
    HBVReducao; φ(a)φ(b) ≤ φ(ab) é `Nat.totient_super_multiplicative` (Mathlib); o número de
    caracteres módulo k é `DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity` (Mathlib).
-/
import HBVGrande
import HBVPequeno
import HBVReducao
import PaperLib.NumberTheory.Sieve.FullBombieriVinogradov
import Mathlib.Tactic

open Finset DirichletCharacter ArithmeticFunction

namespace BVMu

/-! ## 1. O supremo `G` e a cota pontual por `q` -/

/-- `G s ψ Z = sup_{y∈[2,Z]} ‖Ts s ψ y‖`. -/
noncomputable def G (s : ℕ) {r : ℕ} (ψ : DirichletCharacter ℂ r) (Z : ℝ) : ℝ :=
  sSup ((fun y ↦ ‖Ts s ψ y‖) '' Set.Icc 2 Z)

lemma bddAbove_Ts (s : ℕ) {r : ℕ} (ψ : DirichletCharacter ℂ r) (Z : ℝ) :
    BddAbove ((fun y ↦ ‖Ts s ψ y‖) '' Set.Icc 2 Z) := by
  refine ⟨max Z 0, ?_⟩
  rintro _ ⟨y, ⟨hy2, hyZ⟩, rfl⟩
  exact (norm_Ts_le s ψ y).trans
    ((Nat.floor_le (by linarith)).trans (hyZ.trans (le_max_left _ _)))

lemma G_nonneg (s : ℕ) {r : ℕ} (ψ : DirichletCharacter ℂ r) (Z : ℝ) : 0 ≤ G s ψ Z :=
  Real.sSup_nonneg (by rintro _ ⟨y, _, rfl⟩; exact norm_nonneg _)

lemma Ts_le_G (s : ℕ) {r : ℕ} (ψ : DirichletCharacter ℂ r) {X Z : ℝ} (hX : 2 ≤ X)
    (hXZ : X ≤ Z) : ‖Ts s ψ X‖ ≤ G s ψ Z :=
  le_csSup (bddAbove_Ts s ψ Z) ⟨X, ⟨hX, hXZ⟩, rfl⟩

lemma sum_G_nonneg (s : ℕ) (r : ℕ) (Z : ℝ) :
    0 ≤ ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter
      DirichletCharacter.IsPrimitive, G s ψ Z :=
  Finset.sum_nonneg fun ψ _ => G_nonneg s ψ Z

/-- A parcela `e` da cota pontual por `q`. -/
noncomputable def Vq (Y : ℝ) (q e : ℕ) : ℝ :=
  ((q / e).totient : ℝ)⁻¹ * ∑ r ∈ (q / e).divisors, ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter
    DirichletCharacter.IsPrimitive, G (q / r) ψ (Y / e)

lemma Vq_nonneg (Y : ℝ) (q e : ℕ) : 0 ≤ Vq Y q e :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun r _ => sum_G_nonneg _ r _)

/-- **Cota pontual por `q`** (resíduo qualquer, `t ≤ Y`):
`|Σ_{n≤t, n≡a (q)} μ(n)| ≤ 1 + Σ_{e|q} φ(q/e)⁻¹ Σ_{r|q/e} Σ_{ψ prim. mod r} G(q/r, ψ, Y/e)`. -/
theorem prog_le_G {q : ℕ} (hq : 1 ≤ q) (a t : ℕ) {Y : ℝ} (htY : (t : ℝ) ≤ Y) :
    |∑ n ∈ (Icc 1 t).filter (fun n => n % q = a % q), (moebius n : ℝ)| ≤
      1 + ∑ e ∈ q.divisors, Vq Y q e := by
  set e₀ := Nat.gcd (a % q) q with he₀
  set k := q / e₀ with hk
  have he₀q : e₀ ∣ q := Nat.gcd_dvd_right _ _
  have he₀pos : 0 < e₀ := Nat.gcd_pos_of_pos_right _ hq
  have he₀mem : e₀ ∈ q.divisors := Nat.mem_divisors.mpr ⟨he₀q, by omega⟩
  have hk1 : 1 ≤ k := Nat.div_pos (Nat.le_of_dvd hq he₀q) he₀pos
  have : NeZero k := ⟨by omega⟩
  have hmain := prog_le_chars hq a t
  rw [← he₀, ← hk] at hmain
  set X : ℕ := t / e₀ with hX
  have hterm_nn : ∀ e ∈ q.divisors, 0 ≤ Vq Y q e := fun e _ => Vq_nonneg Y q e
  have hRHS_nn := Finset.sum_nonneg hterm_nn
  have htot_pos : (0 : ℝ) < k.totient := by exact_mod_cast Nat.totient_pos.mpr hk1
  by_cases hX2 : X < 2
  · have h1 : ∀ χ : DirichletCharacter ℂ k, ‖Ts q χ (X : ℝ)‖ ≤ 1 := fun χ => by
      refine (norm_Ts_le q χ X).trans ?_
      rw [Nat.floor_natCast]; exact_mod_cast (by omega : X ≤ 1)
    have hcard : ((Finset.univ : Finset (DirichletCharacter ℂ k)).card : ℝ) = k.totient := by
      rw [Finset.card_univ, Fintype.card_eq_nat_card,
        DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
    calc _ ≤ (k.totient : ℝ)⁻¹ * ∑ χ : DirichletCharacter ℂ k, ‖Ts q χ (X : ℝ)‖ := hmain
      _ ≤ (k.totient : ℝ)⁻¹ * ∑ _χ : DirichletCharacter ℂ k, (1 : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun χ _ => h1 χ) (by positivity)
      _ = 1 := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one, hcard]
          exact inv_mul_cancel₀ htot_pos.ne'
      _ ≤ _ := le_add_of_nonneg_right hRHS_nn
  · have hX2' : (2 : ℝ) ≤ X := by exact_mod_cast (not_lt.mp hX2)
    have hXY : (X : ℝ) ≤ Y / e₀ := by
      have he₀r : (0 : ℝ) < e₀ := by exact_mod_cast he₀pos
      calc (X : ℝ) ≤ (t : ℝ) / e₀ := Nat.cast_div_le
        _ ≤ Y / e₀ := div_le_div_of_nonneg_right htY he₀r.le
    have h2 : ∑ χ : DirichletCharacter ℂ k, ‖Ts q χ (X : ℝ)‖ ≤
        ∑ r ∈ k.divisors, ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter
          DirichletCharacter.IsPrimitive, G (q / r) ψ (Y / e₀) := by
      calc ∑ χ : DirichletCharacter ℂ k, ‖Ts q χ (X : ℝ)‖
          = ∑ χ : DirichletCharacter ℂ k, ‖Ts q χ.primitiveCharacter (X : ℝ)‖ :=
            Finset.sum_congr rfl fun χ _ => by rw [Ts_primitive (Nat.div_dvd_of_dvd he₀q)]
        _ ≤ ∑ r ∈ k.divisors, ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter
              DirichletCharacter.IsPrimitive, ‖Ts q ψ (X : ℝ)‖ := sum_Ts_prim_le hk1 q _
        _ ≤ _ := Finset.sum_le_sum fun r hr => Finset.sum_le_sum fun ψ _ => by
            have hrq : r ∣ q := (Nat.dvd_of_mem_divisors hr).trans (Nat.div_dvd_of_dvd he₀q)
            have hTs : Ts q ψ (X : ℝ) = Ts (q / r) ψ (X : ℝ) := by
              conv_lhs => rw [← Nat.mul_div_cancel' hrq]
              exact Ts_mul_level _ ψ _
            rw [hTs]; exact Ts_le_G _ ψ hX2' hXY
    calc _ ≤ (k.totient : ℝ)⁻¹ * ∑ χ : DirichletCharacter ℂ k, ‖Ts q χ (X : ℝ)‖ := hmain
      _ ≤ (k.totient : ℝ)⁻¹ * ∑ r ∈ k.divisors, ∑ ψ ∈ (Finset.univ :
            Finset (DirichletCharacter ℂ r)).filter DirichletCharacter.IsPrimitive,
            G (q / r) ψ (Y / e₀) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = Vq Y q e₀ := rfl
      _ ≤ ∑ e ∈ q.divisors, Vq Y q e := Finset.single_le_sum hterm_nn he₀mem
      _ ≤ _ := le_add_of_nonneg_left zero_le_one

/-! ## 2. A soma sobre os condutores -/

/-- Soma sobre os condutores `r ≤ R`. -/
noncomputable def Scond (s : ℕ) (x : ℝ) (R : ℕ) : ℝ :=
  ∑ r ∈ Icc 1 R, (r.totient : ℝ)⁻¹ *
    ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter DirichletCharacter.IsPrimitive,
      G s ψ x

/-- **Condutores pequenos e grandes juntos.** -/
theorem exists_Scond_le (A : ℝ) (hA : 0 < A) :
    ∃ X₅ C₅ : ℝ, Real.exp 20 ≤ X₅ ∧ 0 < C₅ ∧ ∀ x : ℝ, X₅ ≤ x → ∀ R : ℕ,
      (R : ℝ) ≤ Real.sqrt x / (Real.log x) ^ (A + 10) → ∀ s : ℕ, s ≠ 0 →
      (s.divisors.card : ℝ) ≤ x ^ (1 / 8 : ℝ) →
      Scond s x R ≤ C₅ * x / (Real.log x) ^ (A + 2) := by
  obtain ⟨X₃, C₃, hX₃, hC₃, hlg⟩ := exists_large_conductor_Ts_sup_le A hA
  obtain ⟨X₄, C₄, hX₄, hC₄, hsm⟩ := exists_small_conductor_Ts_sup_le A hA
  refine ⟨max X₃ X₄, C₃ + C₄, le_max_of_le_left hX₃, by positivity,
    fun x hx R hR s hs hτ => ?_⟩
  have hx3 : X₃ ≤ x := (le_max_left _ _).trans hx
  have hx4 : X₄ ≤ x := (le_max_right _ _).trans hx
  have hx20 : Real.exp 20 ≤ x := hX₃.trans hx3
  have hlogx : 20 ≤ Real.log x := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 20) hx20
  set P₀ : ℝ := (Real.log x) ^ (2 * A + 20) with hP₀
  have hP₀1 : 1 ≤ P₀ := Real.one_le_rpow (by linarith) (by positivity)
  set f : ℕ → ℝ := fun r => (r.totient : ℝ)⁻¹ *
    ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter DirichletCharacter.IsPrimitive,
      G s ψ x with hf
  have hf0 : ∀ r, 0 ≤ f r := fun r => mul_nonneg (by positivity) (sum_G_nonneg s r x)
  have hsplit : Scond s x R = ∑ r ∈ (Icc 1 R).filter (fun r : ℕ => (r : ℝ) ≤ P₀), f r +
      ∑ r ∈ (Icc 1 R).filter (fun r : ℕ => ¬ (r : ℝ) ≤ P₀), f r :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hsmall : ∑ r ∈ (Icc 1 R).filter (fun r : ℕ => (r : ℝ) ≤ P₀), f r ≤
      ∑ r ∈ Icc 1 ⌊P₀⌋₊, f r := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun r hr => ?_) fun r _ _ => hf0 r
    rw [mem_filter, mem_Icc] at hr
    exact mem_Icc.mpr ⟨hr.1.1, Nat.le_floor hr.2⟩
  have hlarge : ∑ r ∈ (Icc 1 R).filter (fun r : ℕ => ¬ (r : ℝ) ≤ P₀), f r ≤
      ∑ r ∈ (Icc 2 ⌊(R : ℝ)⌋₊).filter (fun r : ℕ => P₀ < (r : ℝ)), f r := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun r hr => ?_) fun r _ _ => hf0 r
    rw [mem_filter, mem_Icc] at hr
    have hr2 : 2 ≤ r := by
      have h1 : (1 : ℝ) < r := lt_of_le_of_lt hP₀1 (not_le.mp hr.2)
      exact_mod_cast h1
    rw [mem_filter, mem_Icc, Nat.floor_natCast]
    exact ⟨⟨hr2, hr.1.2⟩, not_le.mp hr.2⟩
  have h1 := hsm x hx4 s hs hτ
  have h2 := hlg x (R : ℝ) hx3 hR s hs hτ
  rw [hsplit]
  calc _ ≤ ∑ r ∈ Icc 1 ⌊P₀⌋₊, f r +
        ∑ r ∈ (Icc 2 ⌊(R : ℝ)⌋₊).filter (fun r : ℕ => P₀ < (r : ℝ)), f r :=
        add_le_add hsmall hlarge
    _ ≤ C₄ * x / (Real.log x) ^ (A + 2) + C₃ * x / (Real.log x) ^ (A + 2) := add_le_add h1 h2
    _ = (C₃ + C₄) * x / (Real.log x) ^ (A + 2) := by ring

/-! ## 3. A soma em `q`: reindexação `q = e·r·j` -/

lemma totient_inv_le {r j : ℕ} (hr : 1 ≤ r) (hj : 1 ≤ j) :
    ((r * j).totient : ℝ)⁻¹ ≤ (r.totient : ℝ)⁻¹ * (j.totient : ℝ)⁻¹ := by
  have hr' : (0 : ℝ) < r.totient := by exact_mod_cast Nat.totient_pos.mpr hr
  have hj' : (0 : ℝ) < j.totient := by exact_mod_cast Nat.totient_pos.mpr hj
  have h := Nat.totient_super_multiplicative r j
  have h' : (r.totient : ℝ) * j.totient ≤ (r * j).totient := by exact_mod_cast h
  rw [← mul_inv]
  exact inv_anti₀ (by positivity) h'

/-- Para `e` fixo: `Σ_{k≤M} φ(k)⁻¹ Σ_{r|k} Σ_ψ G(e·(k/r), ψ, Z) ≤ Σ_{j≤M} φ(j)⁻¹ Scond (e·j) Z (M/j)`. -/
lemma sum_V_le (e M : ℕ) (Z : ℝ) :
    ∑ k ∈ Icc 1 M, (k.totient : ℝ)⁻¹ * ∑ r ∈ k.divisors,
        ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter
          DirichletCharacter.IsPrimitive, G (e * (k / r)) ψ Z ≤
      ∑ j ∈ Icc 1 M, (j.totient : ℝ)⁻¹ * Scond (e * j) Z (M / j) := by
  set F : ℕ → ℕ → ℝ := fun r j => ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter
    DirichletCharacter.IsPrimitive, G (e * j) ψ Z with hF
  have hF0 : ∀ r j, 0 ≤ F r j := fun r j => sum_G_nonneg _ r Z
  have hstep : ∀ k ∈ Icc 1 M, (k.totient : ℝ)⁻¹ * ∑ r ∈ k.divisors, F r (k / r) ≤
      ∑ r ∈ k.divisors, (r.totient : ℝ)⁻¹ * (((k / r).totient : ℝ)⁻¹ * F r (k / r)) := by
    intro k hk
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun r hr => ?_
    have hr1 : 1 ≤ r := Nat.pos_of_mem_divisors hr
    have hk1 : 1 ≤ k := (mem_Icc.mp hk).1
    have hrk : r ∣ k := Nat.dvd_of_mem_divisors hr
    have hj1 : 1 ≤ k / r := Nat.div_pos (Nat.le_of_dvd hk1 hrk) hr1
    have hkr : k = r * (k / r) := (Nat.mul_div_cancel' hrk).symm
    have h := totient_inv_le hr1 hj1
    rw [← hkr] at h
    calc (k.totient : ℝ)⁻¹ * F r (k / r)
        ≤ ((r.totient : ℝ)⁻¹ * ((k / r).totient : ℝ)⁻¹) * F r (k / r) :=
          mul_le_mul_of_nonneg_right h (hF0 _ _)
      _ = _ := by ring
  calc ∑ k ∈ Icc 1 M, (k.totient : ℝ)⁻¹ * ∑ r ∈ k.divisors, F r (k / r)
      ≤ ∑ k ∈ Icc 1 M, ∑ r ∈ k.divisors,
          (r.totient : ℝ)⁻¹ * (((k / r).totient : ℝ)⁻¹ * F r (k / r)) := Finset.sum_le_sum hstep
    _ = ∑ r ∈ Icc 1 M, ∑ j ∈ Icc 1 (M / r),
          (r.totient : ℝ)⁻¹ * ((j.totient : ℝ)⁻¹ * F r j) :=
        sum_divisors_reindex M (fun r j => (r.totient : ℝ)⁻¹ * ((j.totient : ℝ)⁻¹ * F r j))
    _ = ∑ j ∈ Icc 1 M, ∑ r ∈ Icc 1 (M / j),
          (r.totient : ℝ)⁻¹ * ((j.totient : ℝ)⁻¹ * F r j) :=
        sum_hyperbola_swap M (fun r j => (r.totient : ℝ)⁻¹ * ((j.totient : ℝ)⁻¹ * F r j))
    _ = ∑ j ∈ Icc 1 M, (j.totient : ℝ)⁻¹ * Scond (e * j) Z (M / j) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        unfold Scond
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        ring

/-- A parcela `(e, k)` da soma reindexada. -/
noncomputable def Vfun (Y : ℝ) (e k : ℕ) : ℝ :=
  (k.totient : ℝ)⁻¹ * ∑ r ∈ k.divisors, ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter
    DirichletCharacter.IsPrimitive, G (e * (k / r)) ψ (Y / e)

lemma quoc_eq {q e r : ℕ} (he : e ∈ q.divisors) (hr : r ∈ (q / e).divisors) :
    q / r = e * (q / e / r) := by
  have heq : e ∣ q := Nat.dvd_of_mem_divisors he
  have hrk : r ∣ q / e := Nat.dvd_of_mem_divisors hr
  have hr0 : 0 < r := Nat.pos_of_mem_divisors hr
  have hq_eq : q = r * (e * (q / e / r)) := by
    calc q = e * (q / e) := (Nat.mul_div_cancel' heq).symm
      _ = e * (r * (q / e / r)) := by rw [Nat.mul_div_cancel' hrk]
      _ = r * (e * (q / e / r)) := by ring
  conv_lhs => rw [hq_eq]
  exact Nat.mul_div_cancel_left _ hr0

lemma Vq_eq (Y : ℝ) {q e : ℕ} (he : e ∈ q.divisors) : Vq Y q e = Vfun Y e (q / e) := by
  unfold Vq Vfun
  exact congrArg (fun z => ((q / e).totient : ℝ)⁻¹ * z)
    (Finset.sum_congr rfl fun r hr => Finset.sum_congr rfl fun ψ _ =>
      congrArg (fun s => G s ψ (Y / e)) (quoc_eq he hr))

lemma prog_le_V {q : ℕ} (hq : 1 ≤ q) (a t : ℕ) {Y : ℝ} (htY : (t : ℝ) ≤ Y) :
    |∑ n ∈ (Icc 1 t).filter (fun n => n % q = a % q), (moebius n : ℝ)| ≤
      1 + ∑ e ∈ q.divisors, Vfun Y e (q / e) := by
  have hsum : ∑ e ∈ q.divisors, Vq Y q e = ∑ e ∈ q.divisors, Vfun Y e (q / e) :=
    Finset.sum_congr rfl fun e he => Vq_eq Y he
  have h := prog_le_G hq a t htY
  rw [hsum] at h
  exact h

/-- A soma em `q` reescrita:
`Σ_{q≤Q'} |E_q| ≤ Q' + Σ_{e≤Q'} Σ_{j≤Q'/e} φ(j)⁻¹ Scond (e j) (Y/e) (Q'/e/j)`. -/
theorem sum_prog_le (Q' : ℕ) (a t : ℕ → ℕ) {Y : ℝ} (htY : ∀ q, (t q : ℝ) ≤ Y) :
    ∑ q ∈ Icc 1 Q', |∑ n ∈ (Icc 1 (t q)).filter (fun n => n % q = a q % q), (moebius n : ℝ)| ≤
      Q' + ∑ e ∈ Icc 1 Q', ∑ j ∈ Icc 1 (Q' / e),
        (j.totient : ℝ)⁻¹ * Scond (e * j) (Y / e) (Q' / e / j) := by
  have hsum1 : ∑ q ∈ Icc 1 Q', (1 + ∑ e ∈ q.divisors, Vfun Y e (q / e)) =
      Q' + ∑ e ∈ Icc 1 Q', ∑ k ∈ Icc 1 (Q' / e), Vfun Y e k := by
    rw [Finset.sum_add_distrib, sum_divisors_reindex Q' (Vfun Y)]
    congr 1
    simp
  calc ∑ q ∈ Icc 1 Q', |∑ n ∈ (Icc 1 (t q)).filter (fun n => n % q = a q % q), (moebius n : ℝ)|
      ≤ ∑ q ∈ Icc 1 Q', (1 + ∑ e ∈ q.divisors, Vfun Y e (q / e)) :=
        Finset.sum_le_sum fun q hq => prog_le_V (mem_Icc.mp hq).1 (a q) (t q) (htY q)
    _ = Q' + ∑ e ∈ Icc 1 Q', ∑ k ∈ Icc 1 (Q' / e), Vfun Y e k := hsum1
    _ ≤ Q' + ∑ e ∈ Icc 1 Q', ∑ j ∈ Icc 1 (Q' / e),
          (j.totient : ℝ)⁻¹ * Scond (e * j) (Y / e) (Q' / e / j) :=
        add_le_add le_rfl (Finset.sum_le_sum fun e _ => sum_V_le e (Q' / e) (Y / e))

end BVMu

#print axioms BVMu.prog_le_G
#print axioms BVMu.exists_Scond_le
#print axioms BVMu.sum_V_le
#print axioms BVMu.sum_prog_le
