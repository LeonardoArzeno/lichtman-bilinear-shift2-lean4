/-
# A matriz de posições da aresta limpa nos arcos menores   (14/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 13/12/2026: "continue até terminar". Lichtman (11.11) com Lü–Wang–Wu (4.46): a partição das
  posições em faixas de inclinação de largura dY/X² e em classes de retas módulo os primos de d dá
  adjacência limitada (no máximo 21 blocos por coluna), e cada bloco é coberto por `bilinear_bloco`.

DEFINIÇÕES
  incl v = y/x;  faixa ω v = ⌊(y/x)/ω⌋;  classe d v = {(p, reta de v mod p) : p primo, p | d}.

O QUE ESTÁ PROVADO (com as hipóteses escritas em cada enunciado)
  * `operador_de_blocos` : se as linhas do bloco b só veem as colunas C_b, cada coluna está em no máximo μ
    blocos e cada bloco tem forma bilinear ≤ Λ·‖x‖·‖y‖, então Σ_v |Σ_{v'} M(v,v')u(v')|² ≤ μΛ²·Σ|u|².
  * `dvd_iff_classe` : para v, v' primitivos e d livre de quadrados, d | det(v, v') ⟺ classe d v = classe d v'.
  * `matriz_posicao` : para posições primitivas com X ≤ x ≤ 16X que passam o primeiro teste com d livre de
    quadrados, e θ LongeRac Q δ com 1/(N+1) + Ξ/Y ≤ δ,
        Σ_v |Σ_{v'} [d | det(v,v')]·ψ₁(det(v,v')/(dY))·e(θ·det(v,v')/d)·u(v')|²
          ≤ 21·Cbloco(2816, Y, Q, N, Ξ)²·Σ_{v'}|u(v')|².

HIPÓTESES (não provadas aqui)
  * nenhuma além das escritas nos enunciados.

DE ONDE VÊM AS HIPÓTESES
  * as posições boas: primeiro teste (9.15) nos estados bons; θ fora dos arcos maiores: `longe_de_menor`.
-/
import H13Bloco
import Mathlib.Tactic

open Finset CircleMethod

namespace H1Lichtman

open CotaDoVazamento

/-! ## 1. Operador a partir de blocos de linhas -/

theorem quad_de_bilinear {S U Λ : ℝ} (hS : 0 ≤ S) (hU : 0 ≤ U) (hΛ : 0 ≤ Λ)
    (h : S ≤ Λ * Real.sqrt S * Real.sqrt U) : S ≤ Λ ^ 2 * U := by
  rcases eq_or_lt_of_le hS with h0 | hpos
  · rw [← h0]; positivity
  · have hs : 0 < Real.sqrt S := Real.sqrt_pos.mpr hpos
    have h1 : Real.sqrt S * Real.sqrt S ≤ (Λ * Real.sqrt U) * Real.sqrt S := by
      rw [Real.mul_self_sqrt hS]
      have e : Λ * Real.sqrt S * Real.sqrt U = (Λ * Real.sqrt U) * Real.sqrt S := by ring
      rw [← e]; exact h
    have h2 : Real.sqrt S ≤ Λ * Real.sqrt U := le_of_mul_le_mul_right h1 hs
    have h3 : S ≤ (Λ * Real.sqrt U) ^ 2 := by
      rw [← Real.sq_sqrt hS]; exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h2 2
    rw [mul_pow, Real.sq_sqrt hU] at h3
    exact h3

theorem soma_blocos {α ι : Type*} [DecidableEq α] (V : Finset α) (I : Finset ι)
    (C : ι → Finset α) (hCV : ∀ b, C b ⊆ V) (f : α → ℝ) :
    ∑ b ∈ I, ∑ v' ∈ C b, f v' = ∑ v' ∈ V, ((I.filter (fun b => v' ∈ C b)).card : ℝ) * f v' := by
  classical
  have e : ∀ b ∈ I, ∑ v' ∈ C b, f v' = ∑ v' ∈ V, if v' ∈ C b then f v' else 0 := by
    intro b _
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (hCV b)]
  rw [Finset.sum_congr rfl e, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun v' _ => ?_)
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

/-- **Operador a partir de blocos de linhas**: se as linhas de cada bloco só veem as colunas `C b`,
cada coluna está em no máximo `μ` dos `C b`, e cada bloco tem forma bilinear ≤ Λ, então a norma do
operador é ≤ √μ·Λ. -/
theorem operador_de_blocos {α ι : Type*} [DecidableEq α] [DecidableEq ι] (V : Finset α)
    (M : α → α → ℂ) (β : α → ι) (C : ι → Finset α) (hCV : ∀ b, C b ⊆ V)
    (hC : ∀ v ∈ V, ∀ v' ∈ V, M v v' ≠ 0 → v' ∈ C (β v))
    {μ : ℕ} (hμ : ∀ v' ∈ V, ((V.image β).filter (fun b => v' ∈ C b)).card ≤ μ)
    {Λ : ℝ} (hΛ0 : 0 ≤ Λ)
    (hbil : ∀ b ∈ V.image β, ∀ x y : α → ℂ,
      ‖∑ v ∈ V.filter (fun v => β v = b), ∑ v' ∈ C b, x v * y v' * M v v'‖ ≤
        Λ * Real.sqrt (∑ v ∈ V.filter (fun v => β v = b), ‖x v‖ ^ 2) *
          Real.sqrt (∑ v' ∈ C b, ‖y v'‖ ^ 2))
    (u : α → ℂ) :
    ∑ v ∈ V, ‖∑ v' ∈ V, M v v' * u v'‖ ^ 2 ≤ μ * Λ ^ 2 * ∑ v' ∈ V, ‖u v'‖ ^ 2 := by
  have hrest : ∀ v ∈ V, ∑ v' ∈ V, M v v' * u v' = ∑ v' ∈ C (β v), M v v' * u v' := by
    intro v hv
    symm
    apply Finset.sum_subset (hCV _)
    intro v' hv' hn
    have : M v v' = 0 := by
      by_contra h
      exact hn (hC v hv v' hv' h)
    rw [this, zero_mul]
  have hbloco : ∀ b ∈ V.image β, ∑ v ∈ V.filter (fun v => β v = b),
      ‖∑ v' ∈ C b, M v v' * u v'‖ ^ 2 ≤ Λ ^ 2 * ∑ v' ∈ C b, ‖u v'‖ ^ 2 := by
    intro b hb
    have hbl := hbil b hb (fun v => (starRingEnd ℂ) (∑ v' ∈ C b, M v v' * u v')) u
    have e : ∑ v ∈ V.filter (fun v => β v = b), ∑ v' ∈ C b,
        (starRingEnd ℂ) (∑ v'' ∈ C b, M v v'' * u v'') * u v' * M v v' =
        ((∑ v ∈ V.filter (fun v => β v = b), ‖∑ v' ∈ C b, M v v' * u v'‖ ^ 2 : ℝ) : ℂ) := by
      push_cast
      refine Finset.sum_congr rfl (fun v _ => ?_)
      rw [← Complex.conj_mul', Finset.mul_sum]
      refine Finset.sum_congr rfl (fun v' _ => ?_)
      ring
    rw [e, Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg (fun v _ => by positivity))]
      at hbl
    simp only [Complex.norm_conj] at hbl
    exact quad_de_bilinear (Finset.sum_nonneg (fun v _ => by positivity))
      (Finset.sum_nonneg (fun v _ => by positivity)) hΛ0 hbl
  calc ∑ v ∈ V, ‖∑ v' ∈ V, M v v' * u v'‖ ^ 2
      = ∑ b ∈ V.image β, ∑ v ∈ V.filter (fun v => β v = b),
          ‖∑ v' ∈ C b, M v v' * u v'‖ ^ 2 := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := β) (t := V.image β)
          (fun v hv => Finset.mem_image_of_mem β hv)]
        refine Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun v hv => ?_))
        obtain ⟨hvV, hvb⟩ := Finset.mem_filter.mp hv
        rw [hrest v hvV, hvb]
    _ ≤ ∑ b ∈ V.image β, Λ ^ 2 * ∑ v' ∈ C b, ‖u v'‖ ^ 2 := Finset.sum_le_sum hbloco
    _ = Λ ^ 2 * ∑ b ∈ V.image β, ∑ v' ∈ C b, ‖u v'‖ ^ 2 := (Finset.mul_sum _ _ _).symm
    _ = Λ ^ 2 * ∑ v' ∈ V, (((V.image β).filter (fun b => v' ∈ C b)).card : ℝ) * ‖u v'‖ ^ 2 := by
        rw [soma_blocos V (V.image β) C hCV]
    _ ≤ Λ ^ 2 * ∑ v' ∈ V, (μ : ℝ) * ‖u v'‖ ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Finset.sum_le_sum
        intro v' hv'
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact_mod_cast hμ v' hv'
    _ = μ * Λ ^ 2 * ∑ v' ∈ V, ‖u v'‖ ^ 2 := by rw [← Finset.mul_sum]; ring

/-! ## 2. Faixas de inclinação e classes de retas -/

/-- A inclinação `y/x`. -/
noncomputable def incl (v : ℕ × ℕ) : ℝ := (v.2 : ℝ) / v.1

/-- O índice da faixa de inclinação de largura `ω`. -/
noncomputable def faixa (ω : ℝ) (v : ℕ × ℕ) : ℤ := ⌊incl v / ω⌋

theorem detN_incl {v v' : ℕ × ℕ} (hx : 0 < v.1) (hx' : 0 < v'.1) :
    (detN v v' : ℝ) = v.1 * v'.1 * (incl v' - incl v) := by
  have h1 : (v.1 : ℝ) ≠ 0 := by exact_mod_cast hx.ne'
  have h2 : (v'.1 : ℝ) ≠ 0 := by exact_mod_cast hx'.ne'
  unfold detN incl; push_cast; field_simp; try ring

theorem faixa_perto {ω : ℝ} (hω : 0 < ω) {v v' : ℕ × ℕ} {K : ℝ}
    (h : |incl v' - incl v| < K * ω) : |(faixa ω v' : ℝ) - faixa ω v| < K + 1 := by
  unfold faixa
  have h1 := Int.floor_le (incl v / ω)
  have h2 := Int.lt_floor_add_one (incl v / ω)
  have h3 := Int.floor_le (incl v' / ω)
  have h4 := Int.lt_floor_add_one (incl v' / ω)
  have h5 : |incl v' / ω - incl v / ω| < K := by
    rw [← sub_div, abs_div, abs_of_pos hω, div_lt_iff₀ hω]; exact h
  rw [abs_lt] at h5 ⊢
  constructor <;> linarith [h5.1, h5.2]

theorem incl_perto {ω : ℝ} (hω : 0 < ω) {v v' : ℕ × ℕ} {K : ℤ}
    (h : |faixa ω v' - faixa ω v| ≤ K) : |incl v' - incl v| < ((K : ℝ) + 1) * ω := by
  unfold faixa at h
  have h1 := Int.floor_le (incl v / ω)
  have h2 := Int.lt_floor_add_one (incl v / ω)
  have h3 := Int.floor_le (incl v' / ω)
  have h4 := Int.lt_floor_add_one (incl v' / ω)
  have hK : |((⌊incl v' / ω⌋ - ⌊incl v / ω⌋ : ℤ) : ℝ)| ≤ K := by exact_mod_cast h
  rw [abs_le] at hK
  push_cast at hK
  have h5 : |incl v' / ω - incl v / ω| < K + 1 := by
    rw [abs_lt]; constructor <;> linarith [hK.1, hK.2]
  rw [← sub_div, abs_div, abs_of_pos hω, div_lt_iff₀ hω] at h5
  exact h5

/-- A classe de retas módulo os primos de `d`. -/
noncomputable def classe (d : ℕ) (v : ℕ × ℕ) : Finset (ℕ × ℕ) :=
  d.primeFactors.image (fun p => (p, linP p v))

theorem classe_iff {d : ℕ} {v v' : ℕ × ℕ} :
    classe d v = classe d v' ↔ ∀ p ∈ d.primeFactors, linP p v = linP p v' := by
  constructor
  · intro h p hp
    have hm : (p, linP p v) ∈ classe d v' := by
      rw [← h]; exact Finset.mem_image_of_mem _ hp
    obtain ⟨p', _, hp'⟩ := Finset.mem_image.mp hm
    have e1 : p' = p := congrArg Prod.fst hp'
    have e2 : linP p' v' = linP p v := congrArg Prod.snd hp'
    rw [e1] at e2; exact e2.symm
  · intro h
    unfold classe
    exact Finset.image_congr (fun p hp => by rw [h p hp])

theorem nao_dvd_ambos {p : ℕ} (hp : p.Prime) {v : ℕ × ℕ} (hcop : Nat.Coprime v.1 v.2) :
    ¬ ((p : ℤ) ∣ (v.1 : ℤ) ∧ (p : ℤ) ∣ (v.2 : ℤ)) := by
  rintro ⟨h1, h2⟩
  have h1' : p ∣ v.1 := Int.natCast_dvd_natCast.mp h1
  have h2' : p ∣ v.2 := Int.natCast_dvd_natCast.mp h2
  have h3 := Nat.dvd_gcd h1' h2'
  rw [Nat.Coprime.gcd_eq_one hcop] at h3
  exact hp.one_lt.ne' (Nat.dvd_one.mp h3)

theorem dvd_iff_classe {d : ℕ} (hsq : Squarefree d) {v v' : ℕ × ℕ}
    (hcop : Nat.Coprime v.1 v.2) (hcop' : Nat.Coprime v'.1 v'.2) :
    (d : ℤ) ∣ detN v v' ↔ classe d v = classe d v' := by
  rw [classe_iff]
  constructor
  · intro h p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    rw [linP_iff hpp (nao_dvd_ambos hpp hcop) (nao_dvd_ambos hpp hcop')]
    exact (Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mem_primeFactors hp)).trans h
  · intro h
    apply dvd_de_primos hsq
    intro p hpp hpd
    have hp : p ∈ d.primeFactors := Nat.mem_primeFactors.mpr ⟨hpp, hpd, hsq.ne_zero⟩
    rw [← linP_iff hpp (nao_dvd_ambos hpp hcop) (nao_dvd_ambos hpp hcop')]
    exact h p hp


/-! ## 3. A matriz de posições -/

theorem Cbloco_nonneg {c Y : ℝ} (hc : 0 ≤ c) (hY : 0 ≤ Y) (Q N : ℕ) {Ξ : ℝ} (hΞ : 0 < Ξ) :
    0 ≤ Cbloco c Y Q N Ξ := by
  unfold Cbloco
  have h1 := Chat_nonneg
  have h2 := Cpsi_nonneg
  have h3 : 0 ≤ 1 + Real.log N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · subst h; simp
    · have := Real.log_nonneg (show (1 : ℝ) ≤ N by exact_mod_cast h); linarith
  have h4 : 0 ≤ Y ^ (0.8 : ℝ) := Real.rpow_nonneg hY _
  have h5 : 0 ≤ Y ^ (1 / 2 : ℝ) := Real.rpow_nonneg hY _
  positivity

open Classical in
/-- **A matriz de posições nos arcos menores** (Lichtman (11.11), LWW (4.46)): para posições
primitivas na caixa `X ≤ x ≤ 16X` que passam o primeiro teste com `d` (livre de quadrados), a matriz
`[d | det]·ψ₁(det/(dY))·e(θ·det/d)` tem norma ≤ √21·Cbloco(2816) se θ é LongeRac Q δ. -/
theorem matriz_posicao {Y : ℝ} (hY : 1 ≤ Y) {d : ℕ} (hd : 0 < d) (hsq : Squarefree d)
    {X : ℕ} (hX : 1 ≤ X) (V : Finset (ℕ × ℕ))
    (hV : ∀ v ∈ V, X ≤ v.1 ∧ v.1 ≤ 16 * X ∧ Nat.Coprime v.1 v.2 ∧
      ∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ Y ^ (1 / 5 : ℝ) → ∀ k : ℤ,
        Y ^ (-(7 / 10 : ℝ)) < |(m : ℝ) * d * rV v - k|)
    {Q N : ℕ} (hN : 1 ≤ N) {δ Ξ θ : ℝ} (hΞ : 0 < Ξ) (hδ : 1 / ((N : ℝ) + 1) + Ξ / Y ≤ δ)
    (hθ : LongeRac Q δ θ) (u : ℕ × ℕ → ℂ) :
    ∑ v ∈ V, ‖∑ v' ∈ V, (if (d : ℤ) ∣ detN v v' then
        (psi1 (((detN v v' / d : ℤ) : ℝ) / Y) : ℂ) * ee (θ * ((detN v v' / d : ℤ) : ℝ)) else 0) *
        u v'‖ ^ 2
      ≤ 21 * Cbloco 2816 Y Q N Ξ ^ 2 * ∑ v' ∈ V, ‖u v'‖ ^ 2 := by
  have hY0 : 0 < Y := by linarith
  have hXr : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  set ω : ℝ := d * Y / (X : ℝ) ^ 2 with hω
  have hω0 : 0 < ω := by positivity
  set β : ℕ × ℕ → ℤ × Finset (ℕ × ℕ) := fun v => (faixa ω v, classe d v) with hβ
  set C : ℤ × Finset (ℕ × ℕ) → Finset (ℕ × ℕ) := fun b =>
    V.filter (fun v' => classe d v' = b.2 ∧ |faixa ω v' - b.1| ≤ 10) with hC
  set M : ℕ × ℕ → ℕ × ℕ → ℂ := fun v v' => if (d : ℤ) ∣ detN v v' then
    (psi1 (((detN v v' / d : ℤ) : ℝ) / Y) : ℂ) * ee (θ * ((detN v v' / d : ℤ) : ℝ)) else 0
    with hM
  have hdist : ∀ v ∈ V, ∀ v' ∈ V,
      |(detN v v' : ℝ)| ≤ 256 * (X : ℝ) ^ 2 * |incl v' - incl v| ∧
      (X : ℝ) ^ 2 * |incl v' - incl v| ≤ |(detN v v' : ℝ)| := by
    intro v hv v' hv'
    obtain ⟨h1, h2, -, -⟩ := hV v hv
    obtain ⟨h1', h2', -, -⟩ := hV v' hv'
    have hx : 0 < v.1 := by omega
    have hx' : 0 < v'.1 := by omega
    have hxr : (0 : ℝ) < v.1 := by exact_mod_cast hx
    have hxr' : (0 : ℝ) < v'.1 := by exact_mod_cast hx'
    rw [detN_incl hx hx', abs_mul, abs_mul, abs_of_pos hxr, abs_of_pos hxr']
    have e1 : (X : ℝ) ≤ v.1 := by exact_mod_cast h1
    have e2 : (v.1 : ℝ) ≤ 16 * X := by exact_mod_cast h2
    have e1' : (X : ℝ) ≤ v'.1 := by exact_mod_cast h1'
    have e2' : (v'.1 : ℝ) ≤ 16 * X := by exact_mod_cast h2'
    have ha := abs_nonneg (incl v' - incl v)
    have hp1 : (v.1 : ℝ) * v'.1 ≤ 256 * (X : ℝ) ^ 2 := by nlinarith
    have hp2 : (X : ℝ) ^ 2 ≤ (v.1 : ℝ) * v'.1 := by nlinarith
    exact ⟨mul_le_mul_of_nonneg_right hp1 ha, mul_le_mul_of_nonneg_right hp2 ha⟩
  have hCV : ∀ b, C b ⊆ V := fun b => Finset.filter_subset _ _
  have hCprop : ∀ v ∈ V, ∀ v' ∈ V, M v v' ≠ 0 → v' ∈ C (β v) := by
    intro v hv v' hv' hne
    have hdv : (d : ℤ) ∣ detN v v' := by
      by_contra h; apply hne; simp only [hM, if_neg h]
    have hpsi : psi1 (((detN v v' / d : ℤ) : ℝ) / Y) ≠ 0 := by
      intro h0; apply hne; simp only [hM, if_pos hdv, h0, Complex.ofReal_zero, zero_mul]
    have h9 : |(((detN v v' / d : ℤ) : ℝ) / Y)| < 9 := by
      by_contra h; push Not at h; exact hpsi (psi1_eq_zero h)
    have hdet9 : |(detN v v' : ℝ)| < 9 * d * Y := by
      obtain ⟨m, hm⟩ := hdv
      have e : ((detN v v' / d : ℤ) : ℝ) = m := by
        rw [hm, Int.mul_ediv_cancel_left _ (by exact_mod_cast hd.ne')]
      rw [e, abs_div, abs_of_pos hY0, div_lt_iff₀ hY0] at h9
      rw [hm]; push_cast; rw [abs_mul, abs_of_pos hdr]; nlinarith
    have hincl : |incl v' - incl v| < 9 * ω := by
      have h := (hdist v hv v' hv').2
      have hX2 : (0 : ℝ) < (X : ℝ) ^ 2 := by positivity
      rw [hω, show 9 * (d * Y / (X : ℝ) ^ 2) = (9 * d * Y) / (X : ℝ) ^ 2 by ring,
        lt_div_iff₀ hX2]
      nlinarith
    have hf := faixa_perto hω0 hincl
    simp only [hC, hβ, Finset.mem_filter]
    refine ⟨hv', ((dvd_iff_classe hsq (hV v hv).2.2.1 (hV v' hv').2.2.1).mp hdv).symm, ?_⟩
    have h' : |((faixa ω v' - faixa ω v : ℤ) : ℝ)| < 10 := by push_cast; linarith [hf]
    have h'' : |faixa ω v' - faixa ω v| < 10 := by exact_mod_cast h'
    exact le_of_lt h''
  have hμ : ∀ v' ∈ V, ((V.image β).filter (fun b => v' ∈ C b)).card ≤ 21 := by
    intro v' hv'
    calc ((V.image β).filter (fun b => v' ∈ C b)).card
        ≤ ((Finset.Icc (faixa ω v' - 10) (faixa ω v' + 10)).image
            (fun j => (j, classe d v'))).card := by
          apply Finset.card_le_card
          intro b hb
          obtain ⟨_, hbC⟩ := Finset.mem_filter.mp hb
          simp only [hC, Finset.mem_filter] at hbC
          obtain ⟨_, hcl, hf⟩ := hbC
          rw [abs_le] at hf
          refine Finset.mem_image.mpr ⟨b.1, Finset.mem_Icc.mpr ⟨by linarith [hf.1, hf.2],
            by linarith [hf.1, hf.2]⟩, Prod.ext rfl hcl⟩
      _ ≤ (Finset.Icc (faixa ω v' - 10) (faixa ω v' + 10)).card := Finset.card_image_le
      _ = 21 := by
          have e : faixa ω v' + 10 + 1 - (faixa ω v' - 10) = 21 := by ring
          rw [Int.card_Icc, e]; rfl
  have hΛ0 := Cbloco_nonneg (c := 2816) (by norm_num) hY0.le Q N hΞ
  have hbil : ∀ b ∈ V.image β, ∀ x y : ℕ × ℕ → ℂ,
      ‖∑ v ∈ V.filter (fun v => β v = b), ∑ v' ∈ C b, x v * y v' * M v v'‖ ≤
        Cbloco 2816 Y Q N Ξ * Real.sqrt (∑ v ∈ V.filter (fun v => β v = b), ‖x v‖ ^ 2) *
          Real.sqrt (∑ v' ∈ C b, ‖y v'‖ ^ 2) := by
    intro b hb x y
    obtain ⟨v₀, hv₀, hβ0⟩ := Finset.mem_image.mp hb
    have hb1 : faixa ω v₀ = b.1 := by rw [← hβ0]
    have hb2 : classe d v₀ = b.2 := by rw [← hβ0]
    obtain ⟨hX0, hX0', hcop0, hdio0⟩ := hV v₀ hv₀
    have hmem : ∀ v ∈ V.filter (fun v => β v = b) ∪ C b,
        v ∈ V ∧ classe d v = b.2 ∧ |faixa ω v - b.1| ≤ 10 := by
      intro v hv
      rcases Finset.mem_union.mp hv with h | h
      · obtain ⟨hvV, hvb⟩ := Finset.mem_filter.mp h
        have h1 : faixa ω v = b.1 := by rw [← hvb]
        have h2 : classe d v = b.2 := by rw [← hvb]
        refine ⟨hvV, h2, ?_⟩
        rw [h1, sub_self, abs_zero]; norm_num
      · simp only [hC, Finset.mem_filter] at h
        exact h
    have e : ∑ v ∈ V.filter (fun v => β v = b), ∑ v' ∈ C b, x v * y v' * M v v' =
        ∑ v ∈ V.filter (fun v => β v = b), ∑ v' ∈ C b, x v * y v' *
          ((psi1 (((detN v v' / d : ℤ) : ℝ) / Y) : ℂ) * ee (θ * ((detN v v' / d : ℤ) : ℝ))) := by
      refine Finset.sum_congr rfl (fun v hv => Finset.sum_congr rfl (fun v' hv' => ?_))
      obtain ⟨hvV, hvc, -⟩ := hmem v (Finset.mem_union_left _ hv)
      obtain ⟨hvV', hvc', -⟩ := hmem v' (Finset.mem_union_right _ hv')
      have hdv : (d : ℤ) ∣ detN v v' := by
        rw [dvd_iff_classe hsq (hV v hvV).2.2.1 (hV v' hvV').2.2.1, hvc, hvc']
      simp only [hM, if_pos hdv]
    rw [e]
    refine bilinear_bloco hY hd (by omega) hcop0 hdio0 (by norm_num : (16 : ℝ) ≤ 2816) _ _ ?_
      hN hΞ hδ hθ x y
    intro v hv
    obtain ⟨hvV, hvc, hvf⟩ := hmem v hv
    obtain ⟨hX1, hX1', hcop1, -⟩ := hV v hvV
    refine ⟨(dvd_iff_classe hsq hcop0 hcop1).mpr (hb2.trans hvc.symm), ?_, ?_⟩
    · have hf : |faixa ω v - faixa ω v₀| ≤ 10 := by rw [hb1]; exact hvf
      have hi := incl_perto hω0 hf
      have hd1 := (hdist v₀ hv₀ v hvV).1
      have hX2 : (0 : ℝ) ≤ (X : ℝ) ^ 2 := by positivity
      have e2 : 256 * (X : ℝ) ^ 2 * ((((10 : ℤ) : ℝ) + 1) * ω) = 2816 * d * Y := by
        rw [hω]; push_cast; field_simp; ring
      have h3 : 256 * (X : ℝ) ^ 2 * |incl v - incl v₀| ≤
          256 * (X : ℝ) ^ 2 * ((((10 : ℤ) : ℝ) + 1) * ω) :=
        mul_le_mul_of_nonneg_left hi.le (by positivity)
      linarith
    · have e1 : (v.1 : ℝ) ≤ 16 * X := by exact_mod_cast hX1'
      have e2 : (X : ℝ) ≤ v₀.1 := by exact_mod_cast hX0
      linarith
  have key := operador_de_blocos V M β C hCV hCprop hμ hΛ0 hbil u
  calc _ ≤ ((21 : ℕ) : ℝ) * Cbloco 2816 Y Q N Ξ ^ 2 * ∑ v' ∈ V, ‖u v'‖ ^ 2 := key
    _ = 21 * Cbloco 2816 Y Q N Ξ ^ 2 * ∑ v' ∈ V, ‖u v'‖ ^ 2 := by norm_num

end H1Lichtman

#print axioms H1Lichtman.operador_de_blocos
#print axioms H1Lichtman.matriz_posicao
