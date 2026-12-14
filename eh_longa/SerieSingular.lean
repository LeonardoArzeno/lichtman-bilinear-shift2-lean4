/-
# A constante dos mostradores: Σ_{d ímpar ≤ w} μ(d)/φ(d) · ln(w/d) → 𝔖 ≥ 1   (12/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 12/12/2026: "tudo que for necessário formalizar e que nós já conseguimos chegar, pode fazer".
  Segunda peça do termo principal dos mostradores (nota de 25/11, vazamento/prova_vazamento.md,
  seção 4: "Σ μ(d)/φ(d) = 0 e −Σ μ(d) ln d/φ(d) = 𝔖, d ímpar").

DEFINIÇÕES
  aS d  = μ(d)/φ(d) se d é ímpar, 0 se d é par
  bS e  = μ(e)·e/φ(e) se e é ímpar, 0 se e é par
  BS v  = Σ_{e ∣ v} bS e
  gS v  = BS v / v
  FaS w = Σ_{1 ≤ d ≤ w} aS d · ln(w/d)
  SS    = Σ_{v ≥ 1} gS v                      (a constante 𝔖)

O QUE ESTÁ PROVADO (sem hipótese)
  * `aS_convolucao` : aS d = Σ_{u·v = d} μ(u)/u · gS v.
  * `FaS_eq_soma`   : FaS w = Σ_{v ≤ w} gS v · F1(w/v), com F1 de SomaDeMobiusComLog.lean.
  * `gS_abs_summable` : Σ_v |gS v| converge.
  * `SS_produto`    : os produtos parciais Π_{p < n} (fator local de p) tendem a SS.
  * `fator_dois`, `fator_impar` : o fator local é 2 em p = 2 e 1 − 1/(p−1)² em p ímpar.
  * `SS_eq_tprod`   : SS = Π_p (2 se p = 2; 1 − 1/(p−1)² se p ímpar): é a constante dos primos gêmeos
                      de Hardy–Littlewood, 2·C₂ = 1,3203…
  * `um_le_SS`      : 1 ≤ SS.
  * `FaS_limitada`  : existe C com |FaS w| ≤ C para todo w real.
  * `FaS_tendsto`   : FaS w → SS quando w → ∞.

DE ONDE VEM O QUE É USADO
  * `F1_tendsto`, `F1_limitada`, `soma_hiperbole` : SomaDeMobiusComLog.lean (este diretório).
  * Mathlib: produto de Euler para funções multiplicativas (`EulerProduct.eulerProduct`,
    `EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum`), inversão de Möbius
    (`ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq`), convergência dominada para séries
    (`tendsto_tsum_of_dominated_convergence`).
-/
import SomaDeMobiusComLog
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.SmoothNumbers
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

open Filter

namespace MostradoresEHLonga

local notation "μ" => ArithmeticFunction.moebius

/-! ## 1. As funções -/

/-- `a(d) = μ(d)/φ(d)` para `d` ímpar, 0 para `d` par. -/
noncomputable def aS (d : ℕ) : ℝ :=
  if Odd d then ((μ d : ℤ) : ℝ) / (d.totient : ℝ) else 0

/-- `b(e) = μ(e)·e/φ(e)` para `e` ímpar, 0 para `e` par. -/
noncomputable def bS (e : ℕ) : ℝ :=
  if Odd e then ((μ e : ℤ) : ℝ) * e / (e.totient : ℝ) else 0

/-- `B(v) = Σ_{e ∣ v} b(e)`. -/
noncomputable def BS (v : ℕ) : ℝ := ∑ e ∈ v.divisors, bS e

/-- `g(v) = B(v)/v`. -/
noncomputable def gS (v : ℕ) : ℝ := BS v / v

/-- `F_a(w) = Σ_{d ≤ w} a(d)·ln(w/d)`. -/
noncomputable def FaS (w : ℝ) : ℝ := ∑ d ∈ Finset.Icc 1 ⌊w⌋₊, aS d * Real.log (w / d)

/-- A constante `𝔖 = Σ_v g(v)`. -/
noncomputable def SS : ℝ := ∑' v : ℕ, gS v

theorem aS_eq (d : ℕ) : aS d = bS d / d := by
  unfold aS bS
  split_ifs with h
  · have hd : (d : ℝ) ≠ 0 := by
      have : d ≠ 0 := by
        rintro rfl
        revert h
        decide
      exact_mod_cast this
    rw [mul_div_right_comm, mul_div_assoc, div_self hd, mul_one]
  · simp

/-! ## 2. A convolução -/

theorem bS_inversao {d : ℕ} (hd : 0 < d) :
    ∑ x ∈ d.divisorsAntidiagonal, ((μ x.1 : ℤ) : ℝ) * BS x.2 = bS d :=
  (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (R := ℝ) (f := bS) (g := BS)).mp
    (fun _ _ => rfl) d hd

/-- **Convolução**: `a = (μ/id) ⋆ g`. -/
theorem aS_convolucao {d : ℕ} (hd : 0 < d) :
    aS d = ∑ x ∈ d.divisorsAntidiagonal, (((μ x.1 : ℤ) : ℝ) / x.1) * gS x.2 := by
  rw [aS_eq, ← bS_inversao hd, Finset.sum_div]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hx' := Nat.mem_divisorsAntidiagonal.mp hx
  have e : (d : ℝ) = (x.1 : ℝ) * (x.2 : ℝ) := by
    rw [← hx'.1]
    exact Nat.cast_mul _ _
  unfold gS
  rw [e]
  ring

/-- **`F_a` em termos de `F₁`.** -/
theorem FaS_eq_soma (w : ℝ) :
    FaS w = ∑ v ∈ Finset.Icc 1 ⌊w⌋₊, gS v * F1 (w / v) := by
  have h1 : ∀ d ∈ Finset.Icc 1 ⌊w⌋₊, aS d * Real.log (w / d)
      = ∑ x ∈ d.divisorsAntidiagonal,
          (((μ x.1 : ℤ) : ℝ) / x.1) * gS x.2 * Real.log (w / ((x.1 : ℝ) * (x.2 : ℝ))) := by
    intro d hd
    have hd0 : 0 < d := (Finset.mem_Icc.mp hd).1
    rw [aS_convolucao hd0, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hx' := Nat.mem_divisorsAntidiagonal.mp hx
    have e : (d : ℝ) = (x.1 : ℝ) * (x.2 : ℝ) := by
      rw [← hx'.1]
      exact Nat.cast_mul _ _
    rw [e]
  calc FaS w = ∑ d ∈ Finset.Icc 1 ⌊w⌋₊, ∑ x ∈ d.divisorsAntidiagonal,
          (((μ x.1 : ℤ) : ℝ) / x.1) * gS x.2 * Real.log (w / ((x.1 : ℝ) * (x.2 : ℝ))) :=
        Finset.sum_congr rfl h1
    _ = ∑ v ∈ Finset.Icc 1 ⌊w⌋₊, ∑ u ∈ Finset.Icc 1 (⌊w⌋₊ / v),
          (((μ u : ℤ) : ℝ) / u) * gS v * Real.log (w / ((u : ℝ) * (v : ℝ))) :=
        soma_hiperbole
          (fun u v => (((μ u : ℤ) : ℝ) / u) * gS v * Real.log (w / ((u : ℝ) * (v : ℝ)))) ⌊w⌋₊
    _ = ∑ v ∈ Finset.Icc 1 ⌊w⌋₊, gS v * F1 (w / v) := by
        refine Finset.sum_congr rfl fun v _ => ?_
        unfold F1
        rw [Nat.floor_div_natCast, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        have e : w / ((u : ℝ) * (v : ℝ)) = w / (v : ℝ) / (u : ℝ) := by
          rw [div_div, mul_comm]
        rw [e]
        ring

/-! ## 3. Multiplicatividade e potências de primo -/

theorem bS_one : bS 1 = 1 := by
  unfold bS
  rw [ite_eq_left (by decide : Odd 1)]
  simp

theorem bS_mul {m n : ℕ} (h : Nat.Coprime m n) : bS (m * n) = bS m * bS n := by
  unfold bS
  by_cases hm : Odd m
  · by_cases hn : Odd n
    · have hmn : Odd (m * n) := Nat.odd_mul.mpr ⟨hm, hn⟩
      rw [ite_eq_left hmn, ite_eq_left hm, ite_eq_left hn,
        ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime h, Nat.totient_mul h]
      push_cast
      ring
    · have hmn : ¬ Odd (m * n) := fun h' => hn (Nat.odd_mul.mp h').2
      rw [ite_eq_right hmn, ite_eq_right hn, mul_zero]
  · have hmn : ¬ Odd (m * n) := fun h' => hm (Nat.odd_mul.mp h').1
    rw [ite_eq_right hmn, ite_eq_right hm, zero_mul]

/-- `b` como função aritmética. -/
noncomputable def bA : ArithmeticFunction ℝ := ⟨bS, by unfold bS; simp⟩

theorem bA_mult : bA.IsMultiplicative := ⟨bS_one, fun h => bS_mul h⟩

theorem BS_eq (v : ℕ) :
    BS v = ((ArithmeticFunction.zeta : ArithmeticFunction ℝ) * bA) v := by
  rw [ArithmeticFunction.coe_zeta_mul_apply]
  rfl

theorem BS_mul {m n : ℕ} (h : Nat.Coprime m n) : BS (m * n) = BS m * BS n := by
  have hmult : ((ArithmeticFunction.zeta : ArithmeticFunction ℝ) * bA).IsMultiplicative :=
    (ArithmeticFunction.isMultiplicative_zeta.natCast).mul bA_mult
  rw [BS_eq, BS_eq, BS_eq]
  exact hmult.map_mul_of_coprime h

theorem bS_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 2 ≤ k) : bS (p ^ k) = 0 := by
  unfold bS
  have h0 : μ (p ^ k) = 0 := by
    rw [ArithmeticFunction.moebius_apply_prime_pow hp (by omega),
      ite_eq_right (by omega : ¬ k = 1)]
  split_ifs <;> simp [h0]

theorem BS_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) : BS (p ^ k) = 1 + bS p := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  unfold BS
  rw [Nat.sum_divisors_prime_pow hp, Finset.sum_range_succ', pow_zero, bS_one,
    Finset.sum_range_succ', zero_add, pow_one]
  have hz : ∑ j ∈ Finset.range k', bS (p ^ (j + 1 + 1)) = 0 :=
    Finset.sum_eq_zero fun j _ => bS_prime_pow hp (by omega)
  rw [hz]
  ring

theorem bS_two : bS 2 = 0 := by
  unfold bS
  rw [ite_eq_right (by decide : ¬ Odd 2)]

theorem bS_prime_odd {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    bS p = -((p : ℝ) / ((p : ℝ) - 1)) := by
  have hodd : Odd p := hp.odd_of_ne_two hp2
  unfold bS
  rw [ite_eq_left hodd, ArithmeticFunction.moebius_apply_prime hp, Nat.totient_prime hp,
    Nat.cast_sub hp.one_le]
  push_cast
  ring

theorem gS_zero : gS 0 = 0 := by
  simp [gS]

theorem gS_one : gS 1 = 1 := by
  simp [gS, BS, bS_one]

theorem gS_mul {m n : ℕ} (h : Nat.Coprime m n) : gS (m * n) = gS m * gS n := by
  unfold gS
  rw [BS_mul h, Nat.cast_mul]
  ring

theorem gS_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    gS (p ^ k) = (1 + bS p) * (1 / (p : ℝ)) ^ k := by
  unfold gS
  rw [BS_prime_pow hp hk, Nat.cast_pow, one_div, inv_pow, div_eq_mul_inv]

theorem beta_cota {p : ℕ} (hp : p.Prime) : |1 + bS p| ≤ 2 / (p : ℝ) := by
  by_cases hp2 : p = 2
  · subst hp2
    rw [bS_two]
    norm_num
  · rw [bS_prime_odd hp hp2]
    have h3 : (3 : ℝ) ≤ p := by
      have : 3 ≤ p := by
        have := hp.two_le
        omega
      exact_mod_cast this
    have hne : (p : ℝ) - 1 ≠ 0 := by linarith
    have e : 1 + -((p : ℝ) / ((p : ℝ) - 1)) = -(1 / ((p : ℝ) - 1)) := by
      field_simp
      ring
    rw [e, abs_neg, abs_of_nonneg (by apply div_nonneg <;> linarith),
      div_le_div_iff₀ (by linarith) (by linarith)]
    linarith

/-! ## 4. As séries locais -/

/-- Série local: `f 0 = 1` e `f (k+1) = β·(1/p)^(k+1)` somam `1 + β/(p−1)`. -/
theorem local_hasSum {p : ℕ} (hp : p.Prime) (f : ℕ → ℝ) (β : ℝ) (h0 : f 0 = 1)
    (hf : ∀ k, f (k + 1) = β * (1 / (p : ℝ)) ^ (k + 1)) :
    HasSum f (1 + β / ((p : ℝ) - 1)) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hp0 : (p : ℝ) ≠ 0 := by linarith
  have hpm : (p : ℝ) - 1 ≠ 0 := by linarith
  have hr0 : (0 : ℝ) ≤ 1 / (p : ℝ) := by positivity
  have hr1 : 1 / (p : ℝ) < 1 := by
    rw [div_lt_one (by linarith)]
    exact hp1
  have hgeo := (hasSum_geometric_of_lt_one hr0 hr1).mul_left (β * (1 / (p : ℝ)))
  have h1 : HasSum (fun k : ℕ => f (k + 1)) (β / ((p : ℝ) - 1)) := by
    have e1 : (fun k : ℕ => f (k + 1)) = fun k : ℕ => β * (1 / (p : ℝ)) * (1 / (p : ℝ)) ^ k := by
      funext k
      rw [hf k, pow_succ]
      ring
    have e2 : β * (1 / (p : ℝ)) * (1 - 1 / (p : ℝ))⁻¹ = β / ((p : ℝ) - 1) := by
      have e3 : 1 - 1 / (p : ℝ) = ((p : ℝ) - 1) / p := by
        field_simp
      rw [e3, inv_div]
      field_simp
    rw [e1, ← e2]
    exact hgeo
  have h2 := (hasSum_nat_add_iff 1).mp h1
  simp only [Finset.range_one, Finset.sum_singleton, h0] at h2
  rw [add_comm]
  exact h2

theorem gS_local {p : ℕ} (hp : p.Prime) :
    HasSum (fun n : ℕ => gS (p ^ n)) (1 + (1 + bS p) / ((p : ℝ) - 1)) :=
  local_hasSum hp _ _ (by simp [gS_one])
    (fun k => gS_prime_pow hp (Nat.succ_le_succ (Nat.zero_le k)))

theorem gS_abs_local {p : ℕ} (hp : p.Prime) :
    HasSum (fun n : ℕ => |gS (p ^ n)|) (1 + |1 + bS p| / ((p : ℝ) - 1)) := by
  refine local_hasSum hp _ _ (by simp [gS_one]) (fun k => ?_)
  rw [gS_prime_pow hp (Nat.succ_le_succ (Nat.zero_le k)), abs_mul,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / (p : ℝ)) ^ (k + 1))]

theorem fator_dois : 1 + (1 + bS 2) / (((2 : ℕ) : ℝ) - 1) = 2 := by
  rw [bS_two]
  norm_num

theorem fator_impar {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    1 + (1 + bS p) / ((p : ℝ) - 1) = 1 - 1 / ((p : ℝ) - 1) ^ 2 := by
  rw [bS_prime_odd hp hp2]
  have h3 : (3 : ℝ) ≤ p := by
    have : 3 ≤ p := by
      have := hp.two_le
      omega
    exact_mod_cast this
  have hne : (p : ℝ) - 1 ≠ 0 := by linarith
  field_simp
  ring

/-! ## 5. Convergência absoluta de `Σ g` -/

theorem fator_abs_cota {p : ℕ} (hp : p.Prime) :
    1 + |1 + bS p| / ((p : ℝ) - 1) ≤ Real.exp (4 * (((p : ℝ)) ^ 2)⁻¹) := by
  have hb := beta_cota hp
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hq : 1 / ((p : ℝ) - 1) ≤ 2 / p := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    linarith
  have hq0 : 0 ≤ 1 / ((p : ℝ) - 1) := by
    apply div_nonneg <;> linarith
  have h3 : |1 + bS p| / ((p : ℝ) - 1) ≤ 4 * (((p : ℝ)) ^ 2)⁻¹ := by
    calc |1 + bS p| / ((p : ℝ) - 1) = |1 + bS p| * (1 / ((p : ℝ) - 1)) := by ring
      _ ≤ (2 / p) * (2 / p) := mul_le_mul hb hq hq0 (by positivity)
      _ = 4 * (((p : ℝ)) ^ 2)⁻¹ := by ring
  linarith [Real.add_one_le_exp (4 * (((p : ℝ)) ^ 2)⁻¹)]

/-- **`Σ_v |g(v)|` converge.** -/
theorem gS_abs_summable : Summable (fun v : ℕ => |gS v|) := by
  have hZ : Summable (fun n : ℕ => (((n : ℝ)) ^ 2)⁻¹) :=
    Real.summable_nat_pow_inv.mpr (by norm_num)
  refine summable_of_sum_range_le (c := Real.exp (4 * ∑' n : ℕ, (((n : ℝ)) ^ 2)⁻¹))
    (fun n => abs_nonneg _) fun N => ?_
  have hEP := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum
    (f := fun n : ℕ => |gS n|) (by simp [gS_one])
    (fun {m n} h => by
      show |gS (m * n)| = |gS m| * |gS n|
      rw [gS_mul h, abs_mul])
    (fun {p} hp => by
      have := (gS_abs_local hp).summable
      simpa [Real.norm_eq_abs] using this) N).2
  have h1 : ∑ v ∈ Finset.range N, |gS v| ≤ ∏ p ∈ N.primesBelow, ∑' n : ℕ, |gS (p ^ n)| := by
    classical
    have hsub : ∑ v ∈ Finset.range N, |gS v|
        = ∑ v ∈ (Finset.range N).filter (fun v => 0 < v), |gS v| := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun v _ => ?_
      split_ifs with h
      · rfl
      · have : v = 0 := by omega
        rw [this, gS_zero, abs_zero]
    rw [hsub, ← Finset.sum_subtype_of_mem (fun v => |gS v|) (p := fun v => v ∈ N.smoothNumbers)
      (fun v hv => by
        have hv' := Finset.mem_filter.mp hv
        exact Nat.mem_smoothNumbers_of_lt hv'.2 (Finset.mem_range.mp hv'.1))]
    exact sum_le_hasSum _ (fun _ _ => abs_nonneg _) hEP
  have h2 : ∏ p ∈ N.primesBelow, ∑' n : ℕ, |gS (p ^ n)|
      ≤ ∏ p ∈ N.primesBelow, Real.exp (4 * (((p : ℝ)) ^ 2)⁻¹) := by
    refine Finset.prod_le_prod₀ (fun p _ => tsum_nonneg fun n => abs_nonneg _) fun p hp => ?_
    have hpp : p.Prime := Nat.prime_of_mem_primesBelow hp
    rw [(gS_abs_local hpp).tsum_eq]
    exact fator_abs_cota hpp
  have h3 : ∏ p ∈ N.primesBelow, Real.exp (4 * (((p : ℝ)) ^ 2)⁻¹)
      ≤ Real.exp (4 * ∑' n : ℕ, (((n : ℝ)) ^ 2)⁻¹) := by
    rw [← Real.exp_sum, ← Finset.mul_sum]
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact hZ.sum_le_tsum _ (fun _ _ => by positivity)
  exact h1.trans (h2.trans h3)

theorem gS_summable : Summable gS := summable_abs_iff.mp gS_abs_summable

/-! ## 6. O produto de Euler e a cota `1 ≤ 𝔖` -/

/-- Os produtos parciais dos fatores locais tendem a `𝔖`. -/
theorem SS_produto :
    Tendsto (fun n : ℕ => ∏ p ∈ n.primesBelow, (1 + (1 + bS p) / ((p : ℝ) - 1))) atTop
      (nhds SS) := by
  have h := EulerProduct.eulerProduct (f := gS) gS_one (fun {m n} h => gS_mul h)
    (by simpa [Real.norm_eq_abs] using gS_abs_summable) gS_zero
  refine h.congr fun n => ?_
  exact Finset.prod_congr rfl fun p hp =>
    (gS_local (Nat.prime_of_mem_primesBelow hp)).tsum_eq

theorem produto_telescopico (M : ℕ) (hM : 2 ≤ M) :
    ∏ k ∈ Finset.Icc 3 M, (1 - 1 / ((k : ℝ) - 1) ^ 2) = (M : ℝ) / (2 * ((M : ℝ) - 1)) := by
  induction M, hM using Nat.le_induction with
  | base =>
    rw [Finset.Icc_eq_empty (by norm_num), Finset.prod_empty]
    norm_num
  | succ m hm ih =>
    rw [Finset.prod_Icc_succ_top (show 3 ≤ m + 1 by omega), ih]
    have h2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
    have hm1 : (m : ℝ) - 1 ≠ 0 := by linarith
    have hm0 : (m : ℝ) ≠ 0 := by linarith
    have e : ((m + 1 : ℕ) : ℝ) - 1 = m := by
      push_cast
      ring
    rw [e]
    push_cast
    field_simp
    ring

theorem produto_impar_ge (S : Finset ℕ) (hS : ∀ p ∈ S, 3 ≤ p) :
    1 / 2 ≤ ∏ p ∈ S, (1 - 1 / ((p : ℝ) - 1) ^ 2) := by
  classical
  obtain ⟨M, hM2, hM⟩ : ∃ M, 2 ≤ M ∧ S ⊆ Finset.Icc 3 M := by
    refine ⟨S.sup id + 2, by omega, fun p hp => ?_⟩
    have h1 : p ≤ S.sup id := Finset.le_sup (f := id) hp
    exact Finset.mem_Icc.mpr ⟨hS p hp, by omega⟩
  have hf0 : ∀ k ∈ Finset.Icc 3 M, 0 ≤ 1 - 1 / ((k : ℝ) - 1) ^ 2 := by
    intro k hk
    have h3 : (3 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    have h4 : (1 : ℝ) ≤ ((k : ℝ) - 1) ^ 2 := by nlinarith
    have h5 : 1 / ((k : ℝ) - 1) ^ 2 ≤ 1 := by
      rw [div_le_one (by linarith)]
      exact h4
    linarith
  have hf1 : ∀ k ∈ Finset.Icc 3 M, 1 - 1 / ((k : ℝ) - 1) ^ 2 ≤ 1 := by
    intro k _
    have h5 : 0 ≤ 1 / ((k : ℝ) - 1) ^ 2 := by positivity
    linarith
  have hsplit := Finset.prod_sdiff (f := fun k : ℕ => 1 - 1 / ((k : ℝ) - 1) ^ 2) hM
  have hle1 : ∏ k ∈ Finset.Icc 3 M \ S, (1 - 1 / ((k : ℝ) - 1) ^ 2) ≤ 1 :=
    Finset.prod_le_one₀ (fun k hk => hf0 k (Finset.mem_sdiff.mp hk).1)
      (fun k hk => hf1 k (Finset.mem_sdiff.mp hk).1)
  have hS0 : 0 ≤ ∏ p ∈ S, (1 - 1 / ((p : ℝ) - 1) ^ 2) :=
    Finset.prod_nonneg fun p hp => hf0 p (hM hp)
  have htel := produto_telescopico M hM2
  have hhalf : 1 / 2 ≤ (M : ℝ) / (2 * ((M : ℝ) - 1)) := by
    have h2 : (2 : ℝ) ≤ M := by exact_mod_cast hM2
    rw [div_le_div_iff₀ (by norm_num) (by linarith)]
    linarith
  calc (1 : ℝ) / 2 ≤ ∏ k ∈ Finset.Icc 3 M, (1 - 1 / ((k : ℝ) - 1) ^ 2) := by
        rw [htel]
        exact hhalf
    _ = (∏ k ∈ Finset.Icc 3 M \ S, (1 - 1 / ((k : ℝ) - 1) ^ 2))
          * ∏ p ∈ S, (1 - 1 / ((p : ℝ) - 1) ^ 2) := hsplit.symm
    _ ≤ 1 * ∏ p ∈ S, (1 - 1 / ((p : ℝ) - 1) ^ 2) := mul_le_mul_of_nonneg_right hle1 hS0
    _ = ∏ p ∈ S, (1 - 1 / ((p : ℝ) - 1) ^ 2) := one_mul _

/-- **`1 ≤ 𝔖`.** -/
theorem um_le_SS : 1 ≤ SS := by
  refine ge_of_tendsto SS_produto ?_
  filter_upwards [eventually_ge_atTop 3] with n hn
  classical
  have h2mem : 2 ∈ n.primesBelow := Nat.mem_primesBelow.mpr ⟨by omega, Nat.prime_two⟩
  rw [← Finset.mul_prod_erase _ _ h2mem, fator_dois]
  have hrest : ∏ p ∈ n.primesBelow.erase 2, (1 + (1 + bS p) / ((p : ℝ) - 1))
      = ∏ p ∈ n.primesBelow.erase 2, (1 - 1 / ((p : ℝ) - 1) ^ 2) := by
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp' := Finset.mem_erase.mp hp
    exact fator_impar (Nat.prime_of_mem_primesBelow hp'.2) hp'.1
  rw [hrest]
  have := produto_impar_ge (n.primesBelow.erase 2) (fun p hp => by
    have hp' := Finset.mem_erase.mp hp
    have hpp := Nat.prime_of_mem_primesBelow hp'.2
    have := hpp.two_le
    omega)
  linarith

/-- **`𝔖` é a constante dos primos gêmeos**: `𝔖 = Π_p (2 se p = 2; 1 − 1/(p−1)² se p ímpar)`. -/
theorem SS_eq_tprod :
    SS = ∏' p : Nat.Primes, (if (p : ℕ) = 2 then (2 : ℝ) else 1 - 1 / (((p : ℕ) : ℝ) - 1) ^ 2) := by
  have h := EulerProduct.eulerProduct_tprod (f := gS) gS_one (fun {m n} h => gS_mul h)
    (by simpa [Real.norm_eq_abs] using gS_abs_summable) gS_zero
  unfold SS
  rw [← h]
  refine tprod_congr fun p => ?_
  rw [(gS_local p.2).tsum_eq]
  split_ifs with h2
  · rw [h2]
    exact fator_dois
  · exact fator_impar p.2 h2

/-! ## 7. `F_a` é limitada e tende a `𝔖` -/

theorem FaS_eq_tsum (w : ℝ) : FaS w = ∑' v : ℕ, gS v * F1 (w / v) := by
  rw [FaS_eq_soma]
  symm
  apply tsum_eq_sum
  intro v hv
  rcases Nat.eq_zero_or_pos v with rfl | hv0
  · rw [gS_zero, zero_mul]
  · have hgt : ⌊w⌋₊ < v := by
      by_contra hcon
      exact hv (Finset.mem_Icc.mpr ⟨hv0, not_lt.mp hcon⟩)
    have hw : w < v := Nat.lt_of_floor_lt hgt
    have hvpos : (0 : ℝ) < v := by exact_mod_cast hv0
    have h1 : w / v < 1 := by
      rw [div_lt_one hvpos]
      exact hw
    rw [F1_zero_abaixo h1, mul_zero]

/-- **`F_a` é limitada.** -/
theorem FaS_limitada : ∃ C : ℝ, 0 ≤ C ∧ ∀ w : ℝ, |FaS w| ≤ C := by
  obtain ⟨C, hC0, hC⟩ := F1_limitada
  refine ⟨(∑' v : ℕ, |gS v|) * C, mul_nonneg (tsum_nonneg fun v => abs_nonneg _) hC0,
    fun w => ?_⟩
  rw [FaS_eq_soma]
  calc |∑ v ∈ Finset.Icc 1 ⌊w⌋₊, gS v * F1 (w / v)|
      ≤ ∑ v ∈ Finset.Icc 1 ⌊w⌋₊, |gS v * F1 (w / v)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ v ∈ Finset.Icc 1 ⌊w⌋₊, |gS v| * C := by
        refine Finset.sum_le_sum fun v _ => ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hC _) (abs_nonneg _)
    _ = (∑ v ∈ Finset.Icc 1 ⌊w⌋₊, |gS v|) * C := by rw [Finset.sum_mul]
    _ ≤ (∑' v : ℕ, |gS v|) * C := by
        apply mul_le_mul_of_nonneg_right _ hC0
        exact gS_abs_summable.sum_le_tsum _ (fun v _ => abs_nonneg _)

/-- **`F_a(w) → 𝔖`.** -/
theorem FaS_tendsto : Tendsto FaS atTop (nhds SS) := by
  obtain ⟨C, hC0, hC⟩ := F1_limitada
  have hsum : Summable (fun v : ℕ => |gS v| * C) := gS_abs_summable.mul_right C
  have hlim : ∀ v : ℕ, Tendsto (fun w : ℝ => gS v * F1 (w / v)) atTop (nhds (gS v)) := by
    intro v
    rcases Nat.eq_zero_or_pos v with rfl | hv
    · simp only [gS_zero, zero_mul]
      exact tendsto_const_nhds
    · have hvpos : (0 : ℝ) < v := by exact_mod_cast hv
      have h1 : Tendsto (fun w : ℝ => w / (v : ℝ)) atTop atTop :=
        Filter.Tendsto.atTop_div_const hvpos tendsto_id
      have h2 := (F1_tendsto.comp h1).const_mul (gS v)
      rw [mul_one] at h2
      exact h2
  have hbound : ∀ᶠ w : ℝ in atTop, ∀ v : ℕ, ‖gS v * F1 (w / v)‖ ≤ |gS v| * C :=
    Eventually.of_forall fun w v => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (hC _) (abs_nonneg _)
  have key := tendsto_tsum_of_dominated_convergence hsum hlim hbound
  have e : (fun w : ℝ => ∑' v : ℕ, gS v * F1 (w / v)) = FaS := by
    funext w
    exact (FaS_eq_tsum w).symm
  rw [e] at key
  exact key

end MostradoresEHLonga

#print axioms MostradoresEHLonga.aS_convolucao
#print axioms MostradoresEHLonga.FaS_eq_soma
#print axioms MostradoresEHLonga.gS_abs_summable
#print axioms MostradoresEHLonga.SS_produto
#print axioms MostradoresEHLonga.SS_eq_tprod
#print axioms MostradoresEHLonga.um_le_SS
#print axioms MostradoresEHLonga.FaS_limitada
#print axioms MostradoresEHLonga.FaS_tendsto
