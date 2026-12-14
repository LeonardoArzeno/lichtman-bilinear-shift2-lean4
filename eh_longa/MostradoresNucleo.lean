/-
# Os mostradores em rampa: soma por partes na classe −2 e termo principal   (12/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 12/12/2026: "tudo que for necessário formalizar e que nós já conseguimos chegar, pode fazer".
  Terceira peça da nota de 25/11, vazamento/prova_vazamento.md, seção 4: "soma parcial em
  h₁(ln(N/d)) custa um fator L em cada erro; o termo principal é x·Σ_{d ímpar} μ(d)/φ(d)·W(d/x)".

DEFINIÇÕES
  lp t          = max(0, ln t)                                     (ln₊)
  rampa Y k     = lp(k/Y)                                          (corte em rampa de escala Y)
  fD c n        = lp((n+2)/c)
  gV h N        = Σ_{k·d = N} h(k)·μ(d)       (o funcional g_h de GemeosVazamento.lean, 25/11)
  lamClasse d n = Λ(n) se n ≡ −2 (mod d), 0 se não
  erroClasse x q = sup_{2 ≤ t ≤ x} |ψ(t; q, −2) − t/φ(q)|
                  (ψ(t; q, a) = `Chebyshev.psiIntMod t q a` do PaperLib)
  NivelClasse lvl : existem C e N₁ tais que, para todo N ≥ N₁,
                  Σ_{q ímpar ≤ (N+2)/lvl(N)} erroClasse (N+2) q ≤ C·(N+2)/ln²(N+2)

O QUE ESTÁ PROVADO (sem hipótese)
  * `corte_exato`        : Λ(N) = gV (ln − h) N + gV h N, para todo corte h.
  * `classe_por_partes`  : para f ≥ 0 não decrescente com f(2) = f(1) e |ψ(n; d, −2) − n/φ(d)| ≤ E
                           em 2 ≤ n ≤ N:  |Σ_{n ≤ N, n ≡ −2 (d)} Λ(n) f(n) − (Σ_{n ≤ N} f(n))/φ(d)| ≤ 2·E·f(N+1).
  * `soma_Lambda_pares`  : Σ_{n ≤ N, n par} Λ(n) ≤ ln N.
  * `mostr_troca`        : Σ_n Λ(n)·gV (rampa Y) (n+2) = Σ_{d ≤ N+2} μ(d)·Σ_{n ≡ −2 (d)} Λ(n)·fD (d·Y) n.
  * `nucleo`             : para N ≥ 2, Y ≥ 4 e Σ_{q ímpar ≤ (N+2)/Y} erroClasse (N+2) q ≤ Etot:
        |Σ_{n ≤ N} Λ(n)·gV (rampa Y) (n+2) − Σ_{n ≤ N} FaS((n+2)/Y)|
          ≤ 2·ln(N+3)·Etot + (N+2)/Y · ln N · ln(N+3).
  * `principal`          : |Σ_{n ≤ N} FaS((n+2)/Y) − 𝔖·N| ≤ η·N + (C + |𝔖|)·(W₀·Y + 1),
                           se |FaS| ≤ C e |FaS w − 𝔖| ≤ η para w ≥ W₀.

O QUE ESTÁ PROVADO COM A HIPÓTESE `NivelClasse lvl` (e lvl(N) ≥ ln³(N+2) para N grande)
  * `mostradores_assintotico` : para todo η > 0 existe N₀ tal que, para todo N ≥ N₀ e todo Y com
        lvl(N) ≤ Y ≤ (N+2)/ln(N+2):   |Σ_{n ≤ N} Λ(n)·gV (rampa Y) (n+2) − 𝔖·N| ≤ η·N.

DE ONDE VEM O QUE É USADO
  * `FaS_tendsto`, `FaS_limitada`, `SS` : SerieSingular.lean (este diretório).
  * `Chebyshev.psiIntMod`, `Chebyshev.bddAbove_abs_psiIntMod_sub_image_Icc` : PaperLib
    (PaperLib.NumberTheory.Sieve.BombieriVinogradov / FullBombieriVinogradov).
-/
import SerieSingular
import PaperLib.NumberTheory.Sieve.FullBombieriVinogradov
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

open Filter

namespace MostradoresEHLonga

local notation "μ" => ArithmeticFunction.moebius
local notation "Λ" => ArithmeticFunction.vonMangoldt

/-! ## 1. `ln₊`, a rampa e `fD` -/

/-- `ln₊ t = max(0, ln t)`. -/
noncomputable def lp (t : ℝ) : ℝ := max 0 (Real.log t)

theorem lp_nonneg (t : ℝ) : 0 ≤ lp t := le_max_left _ _

theorem lp_eq_zero {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : lp t = 0 := by
  unfold lp
  exact max_eq_left (Real.log_nonpos h0 h1)

theorem lp_eq_log {t : ℝ} (h1 : 1 ≤ t) : lp t = Real.log t := by
  unfold lp
  exact max_eq_right (Real.log_nonneg h1)

theorem lp_mono {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) : lp s ≤ lp t := by
  unfold lp
  exact max_le_max le_rfl (Real.log_le_log hs hst)

/-- A rampa de escala `Y`: `k ↦ ln₊(k/Y)`. -/
noncomputable def rampa (Y : ℝ) (k : ℕ) : ℝ := lp ((k : ℝ) / Y)

/-- `fD c n = ln₊((n+2)/c)`. -/
noncomputable def fD (c : ℝ) (n : ℕ) : ℝ := lp (((n : ℝ) + 2) / c)

theorem fD_nonneg (c : ℝ) (n : ℕ) : 0 ≤ fD c n := lp_nonneg _

theorem fD_succ {c : ℝ} (hc : 0 < c) (n : ℕ) : fD c n ≤ fD c (n + 1) := by
  unfold fD
  apply lp_mono (by positivity)
  apply div_le_div_of_nonneg_right _ hc.le
  push_cast
  linarith

theorem fD_zero {c : ℝ} (hc : 0 < c) {n : ℕ} (h : (n : ℝ) + 2 ≤ c) : fD c n = 0 := by
  unfold fD
  exact lp_eq_zero (by positivity) ((div_le_one hc).mpr h)

theorem fD_le_log {c : ℝ} (hc : 1 ≤ c) {n M : ℕ} (hn : n ≤ M) :
    fD c n ≤ Real.log ((M : ℝ) + 2) := by
  unfold fD
  have hc0 : 0 < c := by linarith
  have hnM : (n : ℝ) ≤ M := by exact_mod_cast hn
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have h1 : ((n : ℝ) + 2) / c ≤ (M : ℝ) + 2 := by
    rw [div_le_iff₀ hc0]
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ (M : ℝ) + 2 by linarith) (sub_nonneg.mpr hc)]
  have h2 : (1 : ℝ) ≤ (M : ℝ) + 2 := by linarith
  calc lp (((n : ℝ) + 2) / c) ≤ lp ((M : ℝ) + 2) := lp_mono (by positivity) h1
    _ = Real.log ((M : ℝ) + 2) := lp_eq_log h2

/-- `F_a(w)` como soma de `ln₊` com qualquer alcance `D ≥ ⌊w⌋`. -/
theorem FaS_eq_soma_lp {w : ℝ} (hw : 0 < w) {D : ℕ} (hD : ⌊w⌋₊ ≤ D) :
    ∑ d ∈ Finset.Icc 1 D, aS d * lp (w / d) = FaS w := by
  calc ∑ d ∈ Finset.Icc 1 D, aS d * lp (w / d)
      = ∑ d ∈ Finset.Icc 1 ⌊w⌋₊, aS d * lp (w / d) :=
        (Finset.sum_subset (Finset.Icc_subset_Icc_right hD) (fun d hd hnd => by
          obtain ⟨hd1, _⟩ := Finset.mem_Icc.mp hd
          have hdpos : (0 : ℝ) < d := by exact_mod_cast hd1
          have hgt : ⌊w⌋₊ < d := by
            by_contra hcon
            exact hnd (Finset.mem_Icc.mpr ⟨hd1, not_lt.mp hcon⟩)
          have hwd : w < d := Nat.lt_of_floor_lt hgt
          have h1 : w / d ≤ 1 := (div_le_one hdpos).mpr hwd.le
          rw [lp_eq_zero (by positivity) h1, mul_zero])).symm
    _ = FaS w := by
        unfold FaS
        refine Finset.sum_congr rfl fun d hd => ?_
        obtain ⟨hd1, hdw⟩ := Finset.mem_Icc.mp hd
        have hdpos : (0 : ℝ) < d := by exact_mod_cast hd1
        have hdle : (d : ℝ) ≤ w := (Nat.le_floor_iff hw.le).mp hdw
        rw [lp_eq_log ((one_le_div hdpos).mpr hdle)]

/-! ## 2. O funcional `gV` -/

/-- O funcional `g_h(N) = Σ_{k·d = N} h(k)·μ(d)`. -/
noncomputable def gV (h : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ x ∈ N.divisorsAntidiagonal, h x.1 * ((μ x.2 : ℤ) : ℝ)

/-- **Corte exato**: `Λ = (mostradores) + (vazamento)`, para todo corte `h`. -/
theorem corte_exato (h : ℕ → ℝ) (N : ℕ) :
    (Λ N : ℝ) = gV (fun k => Real.log k - h k) N + gV h N := by
  have e : (Λ N : ℝ) = ∑ x ∈ N.divisorsAntidiagonal, Real.log x.1 * ((μ x.2 : ℤ) : ℝ) := by
    have := congrArg (fun F : ArithmeticFunction ℝ => F N)
      ArithmeticFunction.log_mul_moebius_eq_vonMangoldt
    simp only [ArithmeticFunction.mul_apply, ArithmeticFunction.log_apply,
      ArithmeticFunction.intCoe_apply] at this
    exact this.symm
  rw [e]
  unfold gV
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun x _ => by ring)

theorem gV_divisores (h : ℕ → ℝ) (N : ℕ) :
    gV h N = ∑ d ∈ N.divisors, h (N / d) * ((μ d : ℤ) : ℝ) := by
  unfold gV
  exact Nat.sum_divisorsAntidiagonal' (fun a b => h a * ((μ b : ℤ) : ℝ))

theorem gV_linear (a b : ℝ) (h1 h2 : ℕ → ℝ) (N : ℕ) :
    gV (fun k => a * h1 k + b * h2 k) N = a * gV h1 N + b * gV h2 N := by
  unfold gV
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun x _ => by ring)

/-! ## 3. A classe −2 e a soma por partes -/

/-- `Λ(n)` na classe `−2 (mod d)`. -/
noncomputable def lamClasse (d : ℕ) (n : ℕ) : ℝ :=
  if ((n : ℤ) ≡ -2 [ZMOD (d : ℤ)]) then Λ n else 0

theorem lamClasse_nonneg (d n : ℕ) : 0 ≤ lamClasse d n := by
  unfold lamClasse
  split_ifs
  · exact ArithmeticFunction.vonMangoldt_nonneg
  · exact le_rfl

theorem classe_iff_dvd (d n : ℕ) : ((n : ℤ) ≡ -2 [ZMOD (d : ℤ)]) ↔ d ∣ n + 2 := by
  rw [Int.modEq_iff_dvd, ← Int.natCast_dvd_natCast]
  have e : (-2 : ℤ) - (n : ℤ) = -(((n + 2 : ℕ) : ℤ)) := by
    push_cast
    ring
  rw [e, dvd_neg]

theorem parcial_lamClasse (d n : ℕ) :
    parcial (lamClasse d) n = Chebyshev.psiIntMod (n : ℝ) d (-2) := by
  unfold parcial lamClasse
  rw [Chebyshev.psiIntMod_def, Nat.floor_natCast, Finset.sum_filter, Icc_um]

theorem parcial_um (n : ℕ) : parcial (fun _ => (1 : ℝ)) n = n := by
  unfold parcial
  simp

/-- **Soma por partes na classe −2.** -/
theorem classe_por_partes {d N : ℕ} (hN : 2 ≤ N) (f : ℕ → ℝ) (hf0 : ∀ n, 0 ≤ f n)
    (hfm : ∀ n, f n ≤ f (n + 1)) (hf12 : f 2 = f 1) (E : ℝ)
    (hE : ∀ n : ℕ, 2 ≤ n → n ≤ N →
      |Chebyshev.psiIntMod (n : ℝ) d (-2) - (n : ℝ) / (d.totient : ℝ)| ≤ E) :
    |∑ n ∈ Finset.Icc 1 N, lamClasse d n * f n
        - (∑ n ∈ Finset.Icc 1 N, f n) / (d.totient : ℝ)|
      ≤ 2 * E * f (N + 1) := by
  have hE0 : 0 ≤ E := (abs_nonneg _).trans (hE 2 le_rfl hN)
  have h1 := abel (lamClasse d) f 0 N (Nat.zero_le N)
  have h2 := abel (fun _ => (1 : ℝ)) f 0 N (Nat.zero_le N)
  rw [← Icc_um] at h1 h2
  simp only [one_mul, parcial_um, parcial_zero, zero_mul, sub_zero] at h1 h2
  have hsum : ∑ n ∈ Finset.Icc 1 N,
        (parcial (lamClasse d) n - (n : ℝ) / (d.totient : ℝ)) * (f (n + 1) - f n)
      = ∑ n ∈ Finset.Icc 1 N, parcial (lamClasse d) n * (f (n + 1) - f n)
        - (∑ n ∈ Finset.Icc 1 N, (n : ℝ) * (f (n + 1) - f n)) / (d.totient : ℝ) := by
    rw [Finset.sum_div, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun n _ => by ring
  have key : ∑ n ∈ Finset.Icc 1 N, lamClasse d n * f n
        - (∑ n ∈ Finset.Icc 1 N, f n) / (d.totient : ℝ)
      = (parcial (lamClasse d) N - (N : ℝ) / (d.totient : ℝ)) * f (N + 1)
        - ∑ n ∈ Finset.Icc 1 N,
            (parcial (lamClasse d) n - (n : ℝ) / (d.totient : ℝ)) * (f (n + 1) - f n) := by
    rw [hsum, h1, h2]
    ring
  rw [key]
  have hDN : |(parcial (lamClasse d) N - (N : ℝ) / (d.totient : ℝ)) * f (N + 1)|
      ≤ E * f (N + 1) := by
    rw [abs_mul, abs_of_nonneg (hf0 _), parcial_lamClasse]
    exact mul_le_mul_of_nonneg_right (hE N hN le_rfl) (hf0 _)
  have hS : |∑ n ∈ Finset.Icc 1 N,
        (parcial (lamClasse d) n - (n : ℝ) / (d.totient : ℝ)) * (f (n + 1) - f n)|
      ≤ E * f (N + 1) := by
    calc |∑ n ∈ Finset.Icc 1 N,
          (parcial (lamClasse d) n - (n : ℝ) / (d.totient : ℝ)) * (f (n + 1) - f n)|
        ≤ ∑ n ∈ Finset.Icc 1 N,
          |(parcial (lamClasse d) n - (n : ℝ) / (d.totient : ℝ)) * (f (n + 1) - f n)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ Finset.Icc 1 N, E * (f (n + 1) - f n) := by
          refine Finset.sum_le_sum fun n hn => ?_
          obtain ⟨hn1, hnN⟩ := Finset.mem_Icc.mp hn
          have hd0 : 0 ≤ f (n + 1) - f n := sub_nonneg.mpr (hfm n)
          rw [abs_mul, abs_of_nonneg hd0]
          rcases Nat.lt_or_ge n 2 with h | h
          · have e : n = 1 := by omega
            subst e
            rw [show f (1 + 1) = f 2 from rfl, hf12, sub_self, mul_zero, mul_zero]
          · rw [parcial_lamClasse]
            exact mul_le_mul_of_nonneg_right (hE n h hnN) hd0
      _ = E * (f (N + 1) - f (0 + 1)) := by
          rw [← Finset.mul_sum, Icc_um, telescopio f 0 N (Nat.zero_le N)]
      _ ≤ E * f (N + 1) := by
          apply mul_le_mul_of_nonneg_left _ hE0
          linarith [hf0 (0 + 1)]
  have a1 := abs_le.mp hDN
  have a2 := abs_le.mp hS
  rw [abs_le]
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]

/-! ## 4. Os módulos pares -/

/-- `Σ_{n ≤ N, n par} Λ(n) ≤ ln N`. -/
theorem soma_Lambda_pares (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, (if Even n then Λ n else 0) ≤ Real.log N := by
  have hpow : 2 ^ Nat.log 2 N ≤ N := Nat.pow_log_le_self 2 (by omega)
  have hkey : ∀ n ∈ Finset.Icc 1 N, n ∉ (2 ^ Nat.log 2 N).divisors →
      (if Even n then Λ n else 0) = 0 := by
    intro n hn hmem
    by_cases hev : Even n
    · rw [ite_eq_left hev]
      by_contra hne
      apply hmem
      have hpp : IsPrimePow n := ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hne
      obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff n).mp hpp
      have h2 : 2 ∣ p := Nat.Prime.dvd_of_dvd_pow Nat.prime_two (even_iff_two_dvd.mp hev)
      have hp2 : 2 = p := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2
      subst hp2
      have hkJ : k ≤ Nat.log 2 N :=
        Nat.le_log_of_pow_le (by norm_num) (Finset.mem_Icc.mp hn).2
      exact Nat.mem_divisors.mpr ⟨pow_dvd_pow 2 hkJ, by positivity⟩
    · rw [ite_eq_right hev]
  have h1 : ∑ n ∈ Finset.Icc 1 N ∩ (2 ^ Nat.log 2 N).divisors, (if Even n then Λ n else 0)
      = ∑ n ∈ Finset.Icc 1 N, (if Even n then Λ n else 0) := by
    apply Finset.sum_subset Finset.inter_subset_left
    intro n hn hni
    apply hkey n hn
    intro hmem
    exact hni (Finset.mem_inter.mpr ⟨hn, hmem⟩)
  have h2 : ∑ n ∈ Finset.Icc 1 N ∩ (2 ^ Nat.log 2 N).divisors, (if Even n then Λ n else 0)
      ≤ ∑ n ∈ (2 ^ Nat.log 2 N).divisors, (if Even n then Λ n else 0) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
    intro n _ _
    split_ifs
    · exact ArithmeticFunction.vonMangoldt_nonneg
    · exact le_rfl
  have h3 : ∑ n ∈ (2 ^ Nat.log 2 N).divisors, (if Even n then Λ n else 0)
      ≤ ∑ n ∈ (2 ^ Nat.log 2 N).divisors, Λ n := by
    refine Finset.sum_le_sum fun n _ => ?_
    split_ifs
    · exact le_rfl
    · exact ArithmeticFunction.vonMangoldt_nonneg
  have h4 : ∑ n ∈ (2 ^ Nat.log 2 N).divisors, Λ n = Real.log ((2 ^ Nat.log 2 N : ℕ) : ℝ) :=
    ArithmeticFunction.vonMangoldt_sum
  have h5 : Real.log ((2 ^ Nat.log 2 N : ℕ) : ℝ) ≤ Real.log N := by
    apply Real.log_le_log (by positivity)
    exact_mod_cast hpow
  linarith

theorem lamClasse_le_par {d : ℕ} (hd : Even d) (n : ℕ) :
    lamClasse d n ≤ if Even n then Λ n else 0 := by
  unfold lamClasse
  by_cases h : (n : ℤ) ≡ -2 [ZMOD (d : ℤ)]
  · have hdv : d ∣ n + 2 := (classe_iff_dvd d n).mp h
    have h2 : 2 ∣ n + 2 := (even_iff_two_dvd.mp hd).trans hdv
    have hn : Even n := by
      rw [even_iff_two_dvd]
      omega
    rw [ite_eq_left h, ite_eq_left hn]
  · rw [ite_eq_right h]
    split_ifs
    · exact ArithmeticFunction.vonMangoldt_nonneg
    · exact le_rfl

/-! ## 5. A troca: dos divisores de `n + 2` para as classes -/

theorem divisores_filtro {m M : ℕ} (hm : 0 < m) (hM : m ≤ M) :
    m.divisors = (Finset.Icc 1 M).filter (fun d => d ∣ m) := by
  ext d
  simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨hd, _⟩
    exact ⟨⟨Nat.pos_of_dvd_of_pos hd hm, (Nat.le_of_dvd hm hd).trans hM⟩, hd⟩
  · rintro ⟨_, hd⟩
    exact ⟨hd, hm.ne'⟩

theorem termo_mostr (Y : ℝ) {N n : ℕ} (hn : n ∈ Finset.Icc 1 N) :
    (Λ n : ℝ) * gV (rampa Y) (n + 2)
      = ∑ d ∈ Finset.Icc 1 (N + 2),
          ((μ d : ℤ) : ℝ) * (lamClasse d n * fD ((d : ℝ) * Y) n) := by
  obtain ⟨hn1, hnN⟩ := Finset.mem_Icc.mp hn
  rw [gV_divisores, divisores_filtro (show 0 < n + 2 by omega) (show n + 2 ≤ N + 2 by omega),
    Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
  have hdne : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  unfold lamClasse
  by_cases hdv : d ∣ n + 2
  · rw [ite_eq_left hdv, ite_eq_left ((classe_iff_dvd d n).mpr hdv)]
    unfold rampa fD
    rw [Nat.cast_div hdv hdne, div_div]
    push_cast
    ring
  · rw [ite_eq_right hdv, ite_eq_right (fun h => hdv ((classe_iff_dvd d n).mp h))]
    ring

/-- **A troca.** -/
theorem mostr_troca (Y : ℝ) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (Λ n : ℝ) * gV (rampa Y) (n + 2)
      = ∑ d ∈ Finset.Icc 1 (N + 2), ((μ d : ℤ) : ℝ)
          * ∑ n ∈ Finset.Icc 1 N, lamClasse d n * fD ((d : ℝ) * Y) n := by
  rw [Finset.sum_congr rfl (fun n hn => termo_mostr Y hn), Finset.sum_comm]
  exact Finset.sum_congr rfl fun d _ => by rw [Finset.mul_sum]

theorem principal_troca {N : ℕ} {Y : ℝ} (hY : 1 ≤ Y) :
    ∑ n ∈ Finset.Icc 1 N, FaS (((n : ℝ) + 2) / Y)
      = ∑ d ∈ Finset.Icc 1 (N + 2), aS d * ∑ n ∈ Finset.Icc 1 N, fD ((d : ℝ) * Y) n := by
  have hY0 : 0 < Y := by linarith
  have h1 : ∀ n ∈ Finset.Icc 1 N, FaS (((n : ℝ) + 2) / Y)
      = ∑ d ∈ Finset.Icc 1 (N + 2), aS d * fD ((d : ℝ) * Y) n := by
    intro n hn
    have hnN : (n : ℝ) ≤ N := by exact_mod_cast (Finset.mem_Icc.mp hn).2
    have hw : 0 < ((n : ℝ) + 2) / Y := by positivity
    have hfl : ⌊((n : ℝ) + 2) / Y⌋₊ ≤ N + 2 := by
      apply Nat.floor_le_of_le
      have h2 : ((n : ℝ) + 2) / Y ≤ (n : ℝ) + 2 := div_le_self (by positivity) hY
      push_cast
      linarith
    rw [← FaS_eq_soma_lp hw hfl]
    refine Finset.sum_congr rfl fun d _ => ?_
    unfold fD
    rw [div_div, mul_comm Y (d : ℝ)]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  exact Finset.sum_congr rfl fun d _ => by rw [Finset.mul_sum]

/-! ## 6. O erro na classe −2 e a cota por módulo -/

/-- O erro na classe −2: `sup_{2 ≤ t ≤ x} |ψ(t; q, −2) − t/φ(q)|`. -/
noncomputable def erroClasse (x : ℝ) (q : ℕ) : ℝ :=
  sSup ((fun t => |Chebyshev.psiIntMod t q (-2) - t / (q.totient : ℝ)|) '' Set.Icc 2 x)

theorem erroClasse_nonneg (x : ℝ) (q : ℕ) : 0 ≤ erroClasse x q := by
  apply Real.sSup_nonneg
  rintro _ ⟨t, _, rfl⟩
  exact abs_nonneg _

theorem erro_pontual {x : ℝ} {q : ℕ} {t : ℝ} (h2 : 2 ≤ t) (htx : t ≤ x) :
    |Chebyshev.psiIntMod t q (-2) - t / (q.totient : ℝ)| ≤ erroClasse x q :=
  le_csSup (Chebyshev.bddAbove_abs_psiIntMod_sub_image_Icc x q (-2)) ⟨t, ⟨h2, htx⟩, rfl⟩

theorem somas_zero {N : ℕ} {c : ℝ} (hc : 0 < c) (h : (N : ℝ) + 2 ≤ c) (a : ℕ → ℝ) :
    ∑ n ∈ Finset.Icc 1 N, a n * fD c n = 0 := by
  refine Finset.sum_eq_zero fun n hn => ?_
  have hnN : (n : ℝ) ≤ N := by exact_mod_cast (Finset.mem_Icc.mp hn).2
  rw [fD_zero hc (by linarith), mul_zero]

theorem fD_N1 {c : ℝ} (hc : 1 ≤ c) {n N : ℕ} (hn : n ≤ N + 1) :
    fD c n ≤ Real.log ((N : ℝ) + 3) := by
  have h := fD_le_log hc hn
  have e : ((N + 1 : ℕ) : ℝ) + 2 = (N : ℝ) + 3 := by
    push_cast
    ring
  rw [e] at h
  exact h

theorem termo_impar {N : ℕ} (hN : 2 ≤ N) {Y : ℝ} (hY : 4 ≤ Y) {d : ℕ} (hd1 : 1 ≤ d)
    (hodd : Odd d) :
    |((μ d : ℤ) : ℝ) * ∑ n ∈ Finset.Icc 1 N, lamClasse d n * fD ((d : ℝ) * Y) n
        - aS d * ∑ n ∈ Finset.Icc 1 N, fD ((d : ℝ) * Y) n|
      ≤ 2 * Real.log ((N : ℝ) + 3) * erroClasse ((N : ℝ) + 2) d := by
  have hdpos : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  have hc4 : (4 : ℝ) ≤ (d : ℝ) * Y := by nlinarith
  have hc0 : (0 : ℝ) < (d : ℝ) * Y := by linarith
  have hf12 : fD ((d : ℝ) * Y) 2 = fD ((d : ℝ) * Y) 1 := by
    rw [fD_zero hc0 (by norm_num; linarith), fD_zero hc0 (by norm_num; linarith)]
  have hpp := classe_por_partes (d := d) hN (fD ((d : ℝ) * Y)) (fD_nonneg _) (fD_succ hc0)
    hf12 (erroClasse ((N : ℝ) + 2) d)
    (fun n hn2 hnN => erro_pontual (by exact_mod_cast hn2) (by
      have h : (n : ℝ) ≤ N := by exact_mod_cast hnN
      linarith))
  have hfN : fD ((d : ℝ) * Y) (N + 1) ≤ Real.log ((N : ℝ) + 3) :=
    fD_N1 (by linarith) le_rfl
  have hmu : |((μ d : ℤ) : ℝ)| ≤ 1 := by
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
  have hE0 := erroClasse_nonneg ((N : ℝ) + 2) d
  have e : ((μ d : ℤ) : ℝ) * ∑ n ∈ Finset.Icc 1 N, lamClasse d n * fD ((d : ℝ) * Y) n
        - aS d * ∑ n ∈ Finset.Icc 1 N, fD ((d : ℝ) * Y) n
      = ((μ d : ℤ) : ℝ) * (∑ n ∈ Finset.Icc 1 N, lamClasse d n * fD ((d : ℝ) * Y) n
        - (∑ n ∈ Finset.Icc 1 N, fD ((d : ℝ) * Y) n) / (d.totient : ℝ)) := by
    unfold aS
    rw [ite_eq_left hodd]
    ring
  rw [e, abs_mul]
  refine (mul_le_mul hmu hpp (abs_nonneg _) (by norm_num)).trans ?_
  rw [one_mul]
  linarith [mul_le_mul_of_nonneg_left hfN hE0]

theorem termo_par {N : ℕ} (hN : 1 ≤ N) {Y : ℝ} (hY : 1 ≤ Y) {d : ℕ} (hd1 : 1 ≤ d)
    (hev : ¬ Odd d) :
    |((μ d : ℤ) : ℝ) * ∑ n ∈ Finset.Icc 1 N, lamClasse d n * fD ((d : ℝ) * Y) n
        - aS d * ∑ n ∈ Finset.Icc 1 N, fD ((d : ℝ) * Y) n|
      ≤ Real.log N * Real.log ((N : ℝ) + 3) := by
  have hdpos : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  have hc1 : (1 : ℝ) ≤ (d : ℝ) * Y := by nlinarith
  have hd : Even d := Nat.not_odd_iff_even.mp hev
  have ha : aS d = 0 := by
    unfold aS
    rw [ite_eq_right hev]
  have hmu : |((μ d : ℤ) : ℝ)| ≤ 1 := by
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
  have hNr : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hlog3 : 0 ≤ Real.log ((N : ℝ) + 3) := Real.log_nonneg (by linarith)
  have hS : ∑ n ∈ Finset.Icc 1 N, lamClasse d n * fD ((d : ℝ) * Y) n
      ≤ Real.log N * Real.log ((N : ℝ) + 3) := by
    calc ∑ n ∈ Finset.Icc 1 N, lamClasse d n * fD ((d : ℝ) * Y) n
        ≤ ∑ n ∈ Finset.Icc 1 N, (if Even n then Λ n else 0) * Real.log ((N : ℝ) + 3) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hnN := (Finset.mem_Icc.mp hn).2
          have h1 : fD ((d : ℝ) * Y) n ≤ Real.log ((N : ℝ) + 3) :=
            fD_N1 hc1 (by omega)
          have h0 : (0 : ℝ) ≤ if Even n then Λ n else 0 := by
            split_ifs
            · exact ArithmeticFunction.vonMangoldt_nonneg
            · exact le_rfl
          exact mul_le_mul (lamClasse_le_par hd n) h1 (fD_nonneg _ _) h0
      _ = (∑ n ∈ Finset.Icc 1 N, (if Even n then Λ n else 0)) * Real.log ((N : ℝ) + 3) := by
          rw [Finset.sum_mul]
      _ ≤ Real.log N * Real.log ((N : ℝ) + 3) :=
          mul_le_mul_of_nonneg_right (soma_Lambda_pares N hN) hlog3
  have hS0 : 0 ≤ ∑ n ∈ Finset.Icc 1 N, lamClasse d n * fD ((d : ℝ) * Y) n :=
    Finset.sum_nonneg fun n _ => mul_nonneg (lamClasse_nonneg d n) (fD_nonneg _ _)
  rw [ha, zero_mul, sub_zero, abs_mul, abs_of_nonneg hS0]
  exact (mul_le_mul_of_nonneg_right hmu hS0).trans (by rw [one_mul]; exact hS)

/-! ## 7. A desigualdade central -/

/-- **Núcleo**: mostradores em rampa = soma de `F_a` + erro de distribuição + módulos pares. -/
theorem nucleo {N : ℕ} (hN : 2 ≤ N) {Y : ℝ} (hY : 4 ≤ Y) (Etot : ℝ)
    (hE : ∑ d ∈ (Finset.Icc 1 ⌊((N : ℝ) + 2) / Y⌋₊).filter (fun d => Odd d),
        erroClasse ((N : ℝ) + 2) d ≤ Etot) :
    |∑ n ∈ Finset.Icc 1 N, (Λ n : ℝ) * gV (rampa Y) (n + 2)
        - ∑ n ∈ Finset.Icc 1 N, FaS (((n : ℝ) + 2) / Y)|
      ≤ 2 * Real.log ((N : ℝ) + 3) * Etot
        + ((N : ℝ) + 2) / Y * (Real.log N * Real.log ((N : ℝ) + 3)) := by
  classical
  have hY1 : (1 : ℝ) ≤ Y := by linarith
  have hY0 : (0 : ℝ) < Y := by linarith
  have hNr : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hD₀le : ((⌊((N : ℝ) + 2) / Y⌋₊ : ℕ) : ℝ) ≤ ((N : ℝ) + 2) / Y :=
    Nat.floor_le (by positivity)
  have hD₀N : ⌊((N : ℝ) + 2) / Y⌋₊ ≤ N + 2 := by
    have h1 : ((N : ℝ) + 2) / Y ≤ (N : ℝ) + 2 := div_le_self (by positivity) hY1
    have h2 : ((⌊((N : ℝ) + 2) / Y⌋₊ : ℕ) : ℝ) ≤ ((N + 2 : ℕ) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast h2
  have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_natCast_nonneg N
  have hlog3 : 0 ≤ Real.log ((N : ℝ) + 3) := Real.log_nonneg (by linarith)
  have hK : 0 ≤ Real.log N * Real.log ((N : ℝ) + 3) := mul_nonneg hlogN hlog3
  have hterm : ∀ d ∈ Finset.Icc 1 (N + 2),
      |((μ d : ℤ) : ℝ) * ∑ n ∈ Finset.Icc 1 N, lamClasse d n * fD ((d : ℝ) * Y) n
          - aS d * ∑ n ∈ Finset.Icc 1 N, fD ((d : ℝ) * Y) n|
        ≤ 2 * Real.log ((N : ℝ) + 3)
            * (if (d ≤ ⌊((N : ℝ) + 2) / Y⌋₊ ∧ Odd d) then erroClasse ((N : ℝ) + 2) d else 0)
          + (if d ≤ ⌊((N : ℝ) + 2) / Y⌋₊ then Real.log N * Real.log ((N : ℝ) + 3) else 0) := by
    intro d hd
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hdpos : (0 : ℝ) < d := by exact_mod_cast hd1
    by_cases hdD : d ≤ ⌊((N : ℝ) + 2) / Y⌋₊
    · by_cases hodd : Odd d
      · rw [ite_eq_left (⟨hdD, hodd⟩ : d ≤ ⌊((N : ℝ) + 2) / Y⌋₊ ∧ Odd d), ite_eq_left hdD]
        have := termo_impar hN hY hd1 hodd
        linarith
      · rw [ite_eq_right (fun h : d ≤ ⌊((N : ℝ) + 2) / Y⌋₊ ∧ Odd d => hodd h.2),
          ite_eq_left hdD, mul_zero, zero_add]
        exact termo_par (by omega) hY1 hd1 hodd
    · rw [ite_eq_right (fun h : d ≤ ⌊((N : ℝ) + 2) / Y⌋₊ ∧ Odd d => hdD h.1),
        ite_eq_right hdD, mul_zero, add_zero]
      have hgt : ((N : ℝ) + 2) / Y < d := Nat.lt_of_floor_lt (not_le.mp hdD)
      have hc : (N : ℝ) + 2 ≤ (d : ℝ) * Y := by
        rw [div_lt_iff₀ hY0] at hgt
        exact hgt.le
      have hc0 : (0 : ℝ) < (d : ℝ) * Y := by positivity
      have hz : ∑ n ∈ Finset.Icc 1 N, fD ((d : ℝ) * Y) n = 0 :=
        Finset.sum_eq_zero fun n hn => fD_zero hc0 (by
          have h : (n : ℝ) ≤ N := by exact_mod_cast (Finset.mem_Icc.mp hn).2
          linarith)
      rw [somas_zero hc0 hc, hz]
      simp
  have hs1 : ∑ d ∈ Finset.Icc 1 (N + 2),
      (if (d ≤ ⌊((N : ℝ) + 2) / Y⌋₊ ∧ Odd d) then erroClasse ((N : ℝ) + 2) d else 0)
        ≤ Etot := by
    rw [← Finset.sum_filter]
    have hset : (Finset.Icc 1 (N + 2)).filter (fun d => d ≤ ⌊((N : ℝ) + 2) / Y⌋₊ ∧ Odd d)
        = (Finset.Icc 1 ⌊((N : ℝ) + 2) / Y⌋₊).filter (fun d => Odd d) := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨h1, _⟩, h2, h3⟩
        exact ⟨⟨h1, h2⟩, h3⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨⟨h1, h2.trans hD₀N⟩, h2, h3⟩
    rw [hset]
    exact hE
  have hs2 : ∑ d ∈ Finset.Icc 1 (N + 2),
      (if d ≤ ⌊((N : ℝ) + 2) / Y⌋₊ then Real.log N * Real.log ((N : ℝ) + 3) else 0)
        ≤ ((N : ℝ) + 2) / Y * (Real.log N * Real.log ((N : ℝ) + 3)) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ hK
    have hcard : ((Finset.Icc 1 (N + 2)).filter (fun d => d ≤ ⌊((N : ℝ) + 2) / Y⌋₊)).card
        ≤ ⌊((N : ℝ) + 2) / Y⌋₊ := by
      calc ((Finset.Icc 1 (N + 2)).filter (fun d => d ≤ ⌊((N : ℝ) + 2) / Y⌋₊)).card
          ≤ (Finset.Icc 1 ⌊((N : ℝ) + 2) / Y⌋₊).card := by
            apply Finset.card_le_card
            intro d hd
            obtain ⟨hd1, hd2⟩ := Finset.mem_filter.mp hd
            exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hd1).1, hd2⟩
        _ = ⌊((N : ℝ) + 2) / Y⌋₊ := by
            rw [Nat.card_Icc]
            omega
    have hcard' : ((((Finset.Icc 1 (N + 2)).filter
        (fun d => d ≤ ⌊((N : ℝ) + 2) / Y⌋₊)).card : ℕ) : ℝ)
        ≤ ((⌊((N : ℝ) + 2) / Y⌋₊ : ℕ) : ℝ) := by
      exact_mod_cast hcard
    exact hcard'.trans hD₀le
  have h3 : 0 ≤ 2 * Real.log ((N : ℝ) + 3) := mul_nonneg (by norm_num) hlog3
  rw [mostr_troca, principal_troca hY1, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left hs1 h3) hs2

/-! ## 8. O termo principal -/

/-- **Termo principal**: a soma de `F_a` contra `𝔖·N`. -/
theorem principal {N : ℕ} {Y W₀ η C : ℝ} (hY : 0 < Y) (hW₀ : 0 ≤ W₀) (hη0 : 0 ≤ η)
    (hC : ∀ w, |FaS w| ≤ C) (hη : ∀ w, W₀ ≤ w → |FaS w - SS| ≤ η) :
    |∑ n ∈ Finset.Icc 1 N, FaS (((n : ℝ) + 2) / Y) - SS * N|
      ≤ η * N + (C + |SS|) * (W₀ * Y + 1) := by
  classical
  have hK : 0 ≤ C + |SS| := add_nonneg ((abs_nonneg _).trans (hC 0)) (abs_nonneg _)
  have hcard : SS * N = ∑ _n ∈ Finset.Icc 1 N, SS := by
    rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    simp [mul_comm]
  rw [hcard, ← Finset.sum_sub_distrib,
    ← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 N)
      (fun n : ℕ => W₀ ≤ ((n : ℝ) + 2) / Y)]
  have hgood : |∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => W₀ ≤ ((n : ℝ) + 2) / Y),
      (FaS (((n : ℝ) + 2) / Y) - SS)| ≤ η * N := by
    calc |∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => W₀ ≤ ((n : ℝ) + 2) / Y),
          (FaS (((n : ℝ) + 2) / Y) - SS)|
        ≤ ∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => W₀ ≤ ((n : ℝ) + 2) / Y),
          |FaS (((n : ℝ) + 2) / Y) - SS| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => W₀ ≤ ((n : ℝ) + 2) / Y), η :=
          Finset.sum_le_sum fun n hn => hη _ (Finset.mem_filter.mp hn).2
      _ = (((Finset.Icc 1 N).filter (fun n : ℕ => W₀ ≤ ((n : ℝ) + 2) / Y)).card : ℝ) * η := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (N : ℝ) * η := by
          apply mul_le_mul_of_nonneg_right _ hη0
          have h1 := Finset.card_filter_le (Finset.Icc 1 N)
            (fun n : ℕ => W₀ ≤ ((n : ℝ) + 2) / Y)
          rw [Nat.card_Icc] at h1
          have h2 : ((Finset.Icc 1 N).filter (fun n : ℕ => W₀ ≤ ((n : ℝ) + 2) / Y)).card ≤ N := by
            omega
          exact_mod_cast h2
      _ = η * N := mul_comm _ _
  have hbad : |∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => ¬ W₀ ≤ ((n : ℝ) + 2) / Y),
      (FaS (((n : ℝ) + 2) / Y) - SS)| ≤ (C + |SS|) * (W₀ * Y + 1) := by
    have hsub : (Finset.Icc 1 N).filter (fun n : ℕ => ¬ W₀ ≤ ((n : ℝ) + 2) / Y)
        ⊆ Finset.range ⌈W₀ * Y⌉₊ := by
      intro n hn
      have h := (Finset.mem_filter.mp hn).2
      rw [not_le, div_lt_iff₀ hY] at h
      rw [Finset.mem_range, Nat.lt_ceil]
      linarith
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_range] at h1
    have h2 : (⌈W₀ * Y⌉₊ : ℝ) < W₀ * Y + 1 := Nat.ceil_lt_add_one (by positivity)
    have h3 : ((((Finset.Icc 1 N).filter (fun n : ℕ => ¬ W₀ ≤ ((n : ℝ) + 2) / Y)).card : ℕ) : ℝ)
        ≤ (⌈W₀ * Y⌉₊ : ℝ) := by
      exact_mod_cast h1
    calc |∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => ¬ W₀ ≤ ((n : ℝ) + 2) / Y),
          (FaS (((n : ℝ) + 2) / Y) - SS)|
        ≤ ∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => ¬ W₀ ≤ ((n : ℝ) + 2) / Y),
          |FaS (((n : ℝ) + 2) / Y) - SS| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => ¬ W₀ ≤ ((n : ℝ) + 2) / Y), (C + |SS|) := by
          refine Finset.sum_le_sum fun n _ => ?_
          have ha := abs_le.mp (hC (((n : ℝ) + 2) / Y))
          rw [abs_le]
          constructor <;> linarith [ha.1, ha.2, neg_abs_le SS, le_abs_self SS]
      _ = (((Finset.Icc 1 N).filter (fun n : ℕ => ¬ W₀ ≤ ((n : ℝ) + 2) / Y)).card : ℝ)
            * (C + |SS|) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (W₀ * Y + 1) * (C + |SS|) := mul_le_mul_of_nonneg_right (by linarith) hK
      _ = (C + |SS|) * (W₀ * Y + 1) := mul_comm _ _
  exact (abs_add_le _ _).trans (add_le_add hgood hbad)

/-! ## 9. A conta final e o teorema assintótico -/

theorem aritmetica {Nr L l3 lN Y C' K W₀ η : ℝ}
    (hN : 2 ≤ Nr) (hL : 1 ≤ L) (hC' : 0 ≤ C') (hK : 0 ≤ K) (hW₀ : 0 ≤ W₀)
    (hl3 : 0 ≤ l3) (hl3L : l3 ≤ 2 * L) (hlN0 : 0 ≤ lN) (hlN : lN ≤ L)
    (hY3 : L ^ 3 ≤ Y) (hYL : Y ≤ (Nr + 2) / L)
    (hbig : 8 * (8 * C' + 4 + 2 * K * W₀) ≤ η * L) (hbig2 : 4 * K ≤ η * Nr) :
    2 * l3 * (C' * (Nr + 2) / L ^ 2) + (Nr + 2) / Y * (lN * l3)
        + (η / 2 * Nr + K * (W₀ * Y + 1)) ≤ η * Nr := by
  have hLpos : 0 < L := by linarith
  have hNpos : 0 < Nr := by linarith
  have hX : Nr + 2 ≤ 2 * Nr := by linarith
  have hL3pos : 0 < L ^ 3 := by positivity
  have hYpos : 0 < Y := lt_of_lt_of_le hL3pos hY3
  have t1 : 2 * l3 * (C' * (Nr + 2) / L ^ 2) ≤ 8 * C' * Nr / L := by
    have h1 : C' * (Nr + 2) / L ^ 2 ≤ C' * (2 * Nr) / L ^ 2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hX hC') (by positivity)
    have h0 : 0 ≤ C' * (Nr + 2) / L ^ 2 := by positivity
    calc 2 * l3 * (C' * (Nr + 2) / L ^ 2) ≤ 2 * (2 * L) * (C' * (2 * Nr) / L ^ 2) :=
          mul_le_mul (by linarith) h1 h0 (by positivity)
      _ = 8 * C' * Nr / L := by
          field_simp
          ring
  have t2 : (Nr + 2) / Y * (lN * l3) ≤ 4 * Nr / L := by
    have h1 : (Nr + 2) / Y ≤ (2 * Nr) / L ^ 3 :=
      calc (Nr + 2) / Y ≤ (2 * Nr) / Y := div_le_div_of_nonneg_right hX hYpos.le
        _ ≤ (2 * Nr) / L ^ 3 := div_le_div_of_nonneg_left (by positivity) hL3pos hY3
    have h2 : lN * l3 ≤ L * (2 * L) := mul_le_mul hlN hl3L hl3 hLpos.le
    calc (Nr + 2) / Y * (lN * l3) ≤ (2 * Nr) / L ^ 3 * (L * (2 * L)) :=
          mul_le_mul h1 h2 (mul_nonneg hlN0 hl3) (by positivity)
      _ = 4 * Nr / L := by
          field_simp
          ring
  have t3 : K * (W₀ * Y + 1) ≤ 2 * K * W₀ * Nr / L + K := by
    have h1 : Y ≤ 2 * Nr / L := hYL.trans (div_le_div_of_nonneg_right hX hLpos.le)
    have h2 : W₀ * Y ≤ W₀ * (2 * Nr / L) := mul_le_mul_of_nonneg_left h1 hW₀
    calc K * (W₀ * Y + 1) ≤ K * (W₀ * (2 * Nr / L) + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) hK
      _ = 2 * K * W₀ * Nr / L + K := by ring
  have t4 : (8 * C' + 4 + 2 * K * W₀) * Nr / L ≤ η / 8 * Nr := by
    rw [div_le_iff₀ hLpos]
    have := mul_le_mul_of_nonneg_right hbig hNpos.le
    linarith
  have e : (8 * C' + 4 + 2 * K * W₀) * Nr / L
      = 8 * C' * Nr / L + 4 * Nr / L + 2 * K * W₀ * Nr / L := by ring
  rw [e] at t4
  linarith

/-- A hipótese de nível: soma dos erros na classe −2 sobre os módulos ímpares até `(N+2)/lvl N`. -/
def NivelClasse (lvl : ℕ → ℝ) : Prop :=
  ∃ C : ℝ, ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N →
    ∑ d ∈ (Finset.Icc 1 ⌊((N : ℝ) + 2) / lvl N⌋₊).filter (fun d => Odd d),
        erroClasse ((N : ℝ) + 2) d
      ≤ C * ((N : ℝ) + 2) / (Real.log ((N : ℝ) + 2)) ^ 2

theorem log_ge_dois {N : ℕ} (hN : 6 ≤ N) : 2 ≤ Real.log ((N : ℝ) + 2) := by
  have h8 : (8 : ℝ) ≤ (N : ℝ) + 2 := by
    have : (6 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have h1 : Real.log 8 ≤ Real.log ((N : ℝ) + 2) := Real.log_le_log (by norm_num) h8
  have h2 : Real.log (8 : ℝ) = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
    norm_num
  have h3 := Real.log_two_gt_d9
  linarith

/-- O passo com todas as constantes fixadas. -/
theorem passo_final {N : ℕ} {Y C' Ca W₀ η : ℝ} (hN : 6 ≤ N) (hC' : 0 ≤ C') (hW₀ : 0 ≤ W₀)
    (hη : 0 < η) (hCa : ∀ w, |FaS w| ≤ Ca) (hW : ∀ w, W₀ ≤ w → |FaS w - SS| ≤ η / 2)
    (hY3 : (Real.log ((N : ℝ) + 2)) ^ 3 ≤ Y)
    (hYL : Y ≤ ((N : ℝ) + 2) / Real.log ((N : ℝ) + 2))
    (hE : ∑ d ∈ (Finset.Icc 1 ⌊((N : ℝ) + 2) / Y⌋₊).filter (fun d => Odd d),
        erroClasse ((N : ℝ) + 2) d
      ≤ C' * ((N : ℝ) + 2) / (Real.log ((N : ℝ) + 2)) ^ 2)
    (hbig : 8 * (8 * C' + 4 + 2 * (Ca + |SS|) * W₀) ≤ η * Real.log ((N : ℝ) + 2))
    (hbig2 : 4 * (Ca + |SS|) ≤ η * N) :
    |∑ n ∈ Finset.Icc 1 N, (Λ n : ℝ) * gV (rampa Y) (n + 2) - SS * N| ≤ η * N := by
  have hL2 := log_ge_dois hN
  have hN6 : (6 : ℝ) ≤ N := by exact_mod_cast hN
  have hL3 : (8 : ℝ) ≤ (Real.log ((N : ℝ) + 2)) ^ 3 := by
    have : (2 : ℝ) ^ 3 ≤ (Real.log ((N : ℝ) + 2)) ^ 3 := pow_le_pow_left₀ (by norm_num) hL2 3
    linarith
  have hY4 : (4 : ℝ) ≤ Y := by linarith
  have hY0 : (0 : ℝ) < Y := by linarith
  have hK : 0 ≤ Ca + |SS| := add_nonneg ((abs_nonneg _).trans (hCa 0)) (abs_nonneg _)
  have h1 := nucleo (show 2 ≤ N by omega) hY4 _ hE
  have h2 := principal (N := N) hY0 hW₀ (by linarith : (0 : ℝ) ≤ η / 2) hCa hW
  have hl3 : 0 ≤ Real.log ((N : ℝ) + 3) := Real.log_nonneg (by linarith)
  have hl3L : Real.log ((N : ℝ) + 3) ≤ 2 * Real.log ((N : ℝ) + 2) := by
    have e : 2 * Real.log ((N : ℝ) + 2) = Real.log (((N : ℝ) + 2) ^ 2) := by
      rw [Real.log_pow]
      norm_num
    rw [e]
    apply Real.log_le_log (by linarith)
    nlinarith
  have hlN0 : 0 ≤ Real.log (N : ℝ) := Real.log_natCast_nonneg N
  have hlN : Real.log (N : ℝ) ≤ Real.log ((N : ℝ) + 2) :=
    Real.log_le_log (by linarith) (by linarith)
  have hfin := aritmetica (Nr := (N : ℝ)) (L := Real.log ((N : ℝ) + 2))
    (l3 := Real.log ((N : ℝ) + 3)) (lN := Real.log (N : ℝ)) (Y := Y) (C' := C')
    (K := Ca + |SS|) (W₀ := W₀) (η := η) (by linarith) (by linarith) hC' hK hW₀ hl3 hl3L
    hlN0 hlN hY3 hYL hbig hbig2
  have htri := abs_sub_le (∑ n ∈ Finset.Icc 1 N, (Λ n : ℝ) * gV (rampa Y) (n + 2))
    (∑ n ∈ Finset.Icc 1 N, FaS (((n : ℝ) + 2) / Y)) (SS * N)
  linarith

/-- **Mostradores em rampa, com a hipótese de nível**: para todo `η > 0` existe `N₀` tal que, para
todo `N ≥ N₀` e toda escala `Y` com `lvl N ≤ Y ≤ (N+2)/ln(N+2)`,
`|Σ_{n ≤ N} Λ(n)·gV (rampa Y) (n+2) − 𝔖·N| ≤ η·N`. -/
theorem mostradores_assintotico (lvl : ℕ → ℝ) (hlvl : NivelClasse lvl)
    (hgrande : ∃ N₂ : ℕ, ∀ N : ℕ, N₂ ≤ N → (Real.log ((N : ℝ) + 2)) ^ 3 ≤ lvl N)
    (η : ℝ) (hη : 0 < η) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ Y : ℝ, lvl N ≤ Y →
      Y ≤ ((N : ℝ) + 2) / Real.log ((N : ℝ) + 2) →
      |∑ n ∈ Finset.Icc 1 N, (Λ n : ℝ) * gV (rampa Y) (n + 2) - SS * N| ≤ η * N := by
  obtain ⟨C, N₁, hC⟩ := hlvl
  obtain ⟨N₂, hN₂⟩ := hgrande
  obtain ⟨Ca, _, hCa⟩ := FaS_limitada
  obtain ⟨W₁, hW₁⟩ := Metric.tendsto_atTop.mp FaS_tendsto (η / 2) (by positivity)
  have hW : ∀ w, max W₁ 0 ≤ w → |FaS w - SS| ≤ η / 2 := fun w hw => by
    have h := hW₁ w ((le_max_left _ _).trans hw)
    rw [Real.dist_eq] at h
    exact h.le
  have hW₀ : (0 : ℝ) ≤ max W₁ 0 := le_max_right _ _
  have hC' : (0 : ℝ) ≤ max C 0 := le_max_right _ _
  refine ⟨max (max N₁ N₂)
    (max ⌈Real.exp (8 * (8 * max C 0 + 4 + 2 * (Ca + |SS|) * max W₁ 0) / η)⌉₊
      (max 6 ⌈4 * (Ca + |SS|) / η⌉₊)), fun N hN Y hY1 hY2 => ?_⟩
  have hNN₁ : N₁ ≤ N := (le_max_left _ _).trans ((le_max_left _ _).trans hN)
  have hNN₂ : N₂ ≤ N := (le_max_right _ _).trans ((le_max_left _ _).trans hN)
  have hNexp : ⌈Real.exp (8 * (8 * max C 0 + 4 + 2 * (Ca + |SS|) * max W₁ 0) / η)⌉₊ ≤ N :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hN6 : 6 ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN))
  have hNK : ⌈4 * (Ca + |SS|) / η⌉₊ ≤ N :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN))
  have hNr : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hL2 := log_ge_dois hN6
  have hlvl3 := hN₂ N hNN₂
  have hlvlpos : 0 < lvl N := lt_of_lt_of_le (by positivity) hlvl3
  have hYpos : 0 < Y := lt_of_lt_of_le hlvlpos hY1
  -- o erro até o nível (N+2)/Y
  have hE : ∑ d ∈ (Finset.Icc 1 ⌊((N : ℝ) + 2) / Y⌋₊).filter (fun d => Odd d),
        erroClasse ((N : ℝ) + 2) d
      ≤ max C 0 * ((N : ℝ) + 2) / (Real.log ((N : ℝ) + 2)) ^ 2 := by
    have hsub : (Finset.Icc 1 ⌊((N : ℝ) + 2) / Y⌋₊).filter (fun d => Odd d)
        ⊆ (Finset.Icc 1 ⌊((N : ℝ) + 2) / lvl N⌋₊).filter (fun d => Odd d) := by
      apply Finset.filter_subset_filter
      apply Finset.Icc_subset_Icc_right
      apply Nat.floor_le_floor
      exact div_le_div_of_nonneg_left (by linarith) hlvlpos hY1
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun d _ _ => erroClasse_nonneg ((N : ℝ) + 2) d)
    have h2 := hC N hNN₁
    have h3 : C * ((N : ℝ) + 2) / (Real.log ((N : ℝ) + 2)) ^ 2
        ≤ max C 0 * ((N : ℝ) + 2) / (Real.log ((N : ℝ) + 2)) ^ 2 := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
    linarith
  -- as duas condições de tamanho
  have hbig : 8 * (8 * max C 0 + 4 + 2 * (Ca + |SS|) * max W₁ 0)
      ≤ η * Real.log ((N : ℝ) + 2) := by
    have h1 : Real.exp (8 * (8 * max C 0 + 4 + 2 * (Ca + |SS|) * max W₁ 0) / η) ≤ (N : ℝ) + 2 := by
      have h2 : Real.exp (8 * (8 * max C 0 + 4 + 2 * (Ca + |SS|) * max W₁ 0) / η) ≤ (N : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast hNexp)
      linarith
    have h3 : 8 * (8 * max C 0 + 4 + 2 * (Ca + |SS|) * max W₁ 0) / η
        ≤ Real.log ((N : ℝ) + 2) := by
      have := Real.log_le_log (Real.exp_pos _) h1
      rwa [Real.log_exp] at this
    rw [div_le_iff₀ hη] at h3
    linarith
  have hbig2 : 4 * (Ca + |SS|) ≤ η * N := by
    have h1 : 4 * (Ca + |SS|) / η ≤ (N : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hNK)
    rw [div_le_iff₀ hη] at h1
    linarith
  exact passo_final hN6 hC' hW₀ hη hCa hW (hlvl3.trans hY1) hY2 hE hbig hbig2

end MostradoresEHLonga

#print axioms MostradoresEHLonga.corte_exato
#print axioms MostradoresEHLonga.classe_por_partes
#print axioms MostradoresEHLonga.soma_Lambda_pares
#print axioms MostradoresEHLonga.mostr_troca
#print axioms MostradoresEHLonga.nucleo
#print axioms MostradoresEHLonga.principal
#print axioms MostradoresEHLonga.mostradores_assintotico
