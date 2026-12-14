/-
# As células de m e de n como intervalos   (13/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 13/12/2026: "faça a etapa 1 em lean" e "sim, baixe os dois e continue". Sub-etapa 1.2
  (Proposição 8.2 de Lichtman a partir da 8.1). Para aplicar a Proposição 8.1 a M_ρ, a célula de m
  precisa ser um intervalo (u', v'] dentro de [D, 2D]; para a energia de N, a célula de n precisa
  estar num intervalo diádico (N₀, 2N₀].

DEFINIÇÕES
  nenhuma nova.

O QUE ESTÁ PROVADO (com as hipóteses escritas em cada enunciado)
  * `cel_eq_iff`   : v ≥ 1 ⟹ (cel ε v = k ↔ (1 + ε)^k ≤ v < (1 + ε)^{k+1}).
  * `filtro_Ioc`   : {m ∈ (u, v] : lo ≤ m < hi} = (max u (⌈lo⌉₊ − 1), min v (⌈hi⌉₊ − 1)] para lo ≥ 1.
  * `Amc_Ioc`      : Amc c = (u', v'] com todos os elementos em [M(1+ε)^{c₂}, 2M(1+ε)^{c₂}].
  * `Anc_diadico`  : N ≥ 3, ε ≤ 1/10 ⟹ Anc c ⊆ (N₀, 2N₀] com N₀ = ⌈N(1+ε)^{c₃}⌉₊ − 1 ≥ N − 1.

HIPÓTESES (não provadas aqui)
  * nenhuma além das escritas nos enunciados.

DE ONDE VÊM AS HIPÓTESES
  * não há hipóteses externas.
-/
import H1LadoC3
import Mathlib.Tactic

open Finset

namespace H1Lichtman

open CotaDoVazamento

theorem cel_eq_iff {ε v : ℝ} (hε : 0 < ε) (hv : 1 ≤ v) (k : ℕ) :
    cel ε v = k ↔ (1 + ε) ^ k ≤ v ∧ v < (1 + ε) ^ (k + 1) := by
  obtain ⟨h1, h2⟩ := cel_spec hε hv
  have hb : (1 : ℝ) < 1 + ε := by linarith
  constructor
  · rintro rfl; exact ⟨h1, h2⟩
  · rintro ⟨h3, h4⟩
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · -- cel < k: (1+ε)^k ≤ v < (1+ε)^{cel+1} ≤ (1+ε)^k
      have : (1 + ε) ^ (cel ε v + 1) ≤ (1 + ε) ^ k := pow_le_pow_right₀ hb.le (by omega)
      linarith
    · have : (1 + ε) ^ (k + 1) ≤ (1 + ε) ^ (cel ε v) := pow_le_pow_right₀ hb.le (by omega)
      linarith

theorem filtro_Ioc (u v : ℕ) {lo hi : ℝ} (hlo : 1 ≤ lo) (hhi : lo ≤ hi) :
    (Ioc u v).filter (fun m : ℕ => lo ≤ (m : ℝ) ∧ (m : ℝ) < hi)
      = Ioc (max u (⌈lo⌉₊ - 1)) (min v (⌈hi⌉₊ - 1)) := by
  have hc1 : 1 ≤ ⌈lo⌉₊ := Nat.one_le_iff_ne_zero.mpr (by
    intro h; rw [Nat.ceil_eq_zero] at h; linarith)
  have hc2 : 1 ≤ ⌈hi⌉₊ := Nat.one_le_iff_ne_zero.mpr (by
    intro h; rw [Nat.ceil_eq_zero] at h; linarith)
  ext m
  simp only [mem_filter, mem_Ioc, max_lt_iff, le_min_iff]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    have a1 : ⌈lo⌉₊ ≤ m := Nat.ceil_le.mpr h3
    have a2 : m < ⌈hi⌉₊ := Nat.lt_ceil.mpr h4
    omega
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    have a1 : ⌈lo⌉₊ ≤ m := by omega
    have a2 : m < ⌈hi⌉₊ := by omega
    exact ⟨⟨h1, h3⟩, Nat.ceil_le.mp a1, Nat.lt_ceil.mp a2⟩

theorem Amc_Ioc (D : Dados) {ε M : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hM1 : 1 ≤ M)
    (hbm : ∀ m ∈ Ioc D.u₁ D.v₁, M < m ∧ (m : ℝ) ≤ 2 * M) (c : ℕ × ℕ × ℕ) :
    ∃ u' v' : ℕ, D.Amc ε M c = Ioc u' v' ∧
      ∀ d ∈ Ioc u' v', M * (1 + ε) ^ c.2.1 ≤ d ∧ (d : ℝ) ≤ 2 * (M * (1 + ε) ^ c.2.1) := by
  have hM : 0 < M := by linarith
  set lo := M * (1 + ε) ^ c.2.1 with hlo
  set hi := M * (1 + ε) ^ (c.2.1 + 1) with hhi
  have hp : (1 : ℝ) ≤ (1 + ε) ^ c.2.1 := one_le_pow₀ (by linarith)
  have hlo1 : 1 ≤ lo := by rw [hlo]; nlinarith
  have hlohi : lo ≤ hi := by rw [hlo, hhi, pow_succ]; nlinarith
  have hhi2 : hi ≤ 2 * lo := by rw [hlo, hhi, pow_succ]; nlinarith
  have hcar : ∀ m ∈ Ioc D.u₁ D.v₁, (cel ε ((m : ℝ) / M) = c.2.1 ↔ lo ≤ (m : ℝ) ∧ (m : ℝ) < hi) := by
    intro m hm
    have hm1 : 1 ≤ (m : ℝ) / M := by rw [le_div_iff₀ hM]; linarith [(hbm m hm).1]
    rw [cel_eq_iff hε hm1, le_div_iff₀ hM, div_lt_iff₀ hM, hlo, hhi]
    constructor <;> rintro ⟨a, b⟩ <;> exact ⟨by linarith, by linarith⟩
  refine ⟨max D.u₁ (⌈lo⌉₊ - 1), min D.v₁ (⌈hi⌉₊ - 1), ?_, ?_⟩
  · rw [← filtro_Ioc D.u₁ D.v₁ hlo1 hlohi]
    unfold Dados.Amc
    exact filter_congr fun m hm => hcar m hm
  · intro d hd
    have hd' : d ∈ (Ioc D.u₁ D.v₁).filter (fun m : ℕ => lo ≤ (m : ℝ) ∧ (m : ℝ) < hi) := by
      rw [filtro_Ioc D.u₁ D.v₁ hlo1 hlohi]; exact hd
    rw [mem_filter] at hd'
    exact ⟨hd'.2.1, by linarith [hd'.2.2]⟩

theorem Anc_diadico (D : Dados) {ε N : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 10) (hN3 : 3 ≤ N)
    (hbn : ∀ n ∈ Ioc D.u₂ D.v₂, N < n ∧ (n : ℝ) ≤ 2 * N) (c : ℕ × ℕ × ℕ) :
    D.Anc ε N c ⊆ Ioc (⌈N * (1 + ε) ^ c.2.2⌉₊ - 1) (2 * (⌈N * (1 + ε) ^ c.2.2⌉₊ - 1)) ∧
      N - 1 ≤ ((⌈N * (1 + ε) ^ c.2.2⌉₊ - 1 : ℕ) : ℝ) := by
  have hN : 0 < N := by linarith
  set lo := N * (1 + ε) ^ c.2.2 with hlo
  have hp : (1 : ℝ) ≤ (1 + ε) ^ c.2.2 := one_le_pow₀ (by linarith)
  have hloN : N ≤ lo := by rw [hlo]; nlinarith
  have hc1 : 1 ≤ ⌈lo⌉₊ := Nat.one_le_iff_ne_zero.mpr (by
    intro h; rw [Nat.ceil_eq_zero] at h; linarith)
  have hceil : lo ≤ (⌈lo⌉₊ : ℝ) := Nat.le_ceil lo
  have hcast : ((⌈lo⌉₊ - 1 : ℕ) : ℝ) = (⌈lo⌉₊ : ℝ) - 1 := by
    rw [Nat.cast_sub hc1]; simp
  refine ⟨?_, ?_⟩
  · intro n hn
    unfold Dados.Anc at hn
    rw [mem_filter] at hn
    have hmem := hn.1
    have hn1 : 1 ≤ (n : ℝ) / N := by rw [le_div_iff₀ hN]; linarith [(hbn n hmem).1]
    have hc := (cel_eq_iff hε hn1 c.2.2).mp hn.2
    rw [le_div_iff₀ hN, div_lt_iff₀ hN] at hc
    have h1 : lo ≤ (n : ℝ) := by rw [hlo]; linarith [hc.1]
    have h2 : (n : ℝ) < lo * (1 + ε) := by
      have h := hc.2
      rw [pow_succ] at h
      rw [hlo]
      nlinarith
    rw [mem_Ioc]
    constructor
    · have : ⌈lo⌉₊ ≤ n := Nat.ceil_le.mpr h1
      omega
    · -- n < lo(1+ε) ≤ 2(⌈lo⌉ − 1)
      have h3 : lo * (1 + ε) ≤ 2 * ((⌈lo⌉₊ : ℝ) - 1) := by nlinarith
      have h4 : (n : ℝ) ≤ ((2 * (⌈lo⌉₊ - 1) : ℕ) : ℝ) := by
        push_cast [Nat.cast_sub hc1]; linarith
      exact_mod_cast h4
  · rw [hcast]; linarith

end H1Lichtman

#print axioms H1Lichtman.cel_eq_iff
#print axioms H1Lichtman.filtro_Ioc
#print axioms H1Lichtman.Amc_Ioc
#print axioms H1Lichtman.Anc_diadico
