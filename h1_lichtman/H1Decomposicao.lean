/-
# A decomposição de S_Y da seção 6 de Lichtman, deslocamento 2   (13/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 13/12/2026: "faça a etapa 1 em lean". Este arquivo: a passagem de S_Y = Σ_q S_Y(q)² (Lichtman,
  arXiv 2611.28392, (6.11)) para os arcos maiores e para a forma reduzida (9.4) dos arcos menores, no
  deslocamento 2, como identidade exata.

DEFINIÇÕES (D : Dados reúne α, ζ, x, η, J, a caixa (u₁, v₁] × (u₂, v₂], b, Y, L, A₀)
  peso f P      = η(a_f/Y)·ν(m)·b(n),  P = (m, n),  ν = μR_z.
  Tq f q        = Σ_{P ∈ caixa, mn + 2 = a_f q} peso f P   (então S_Y(q) = Σ_f Tq f q: `SY_eq`).
  tdet f g P P' = a_g·mn − a_f·rs   (P' = (r, s); o t de Lichtman (6.14), deslocamento 2).
  primitivo     : mdc(a_g, s) = mdc(a_f, n) = 1.
  Smaj          = Σ_{f,g,P,P'} peso·peso·H^maj(t; a_f, a_g)                          ((6.17))
  SminPrim      = Σ_{mdc(a_f,a_g)=1} Σ_{primitivos} peso·peso·H^min(t; a_f, a_g)      ((9.4))
  Eraw  = Σ_{mdc(a_f,a_g)>1} Σ_q Tq f q·Tq g q            (pares com primo comum: Lema 6.2)
  Emaj  = Σ_{mdc(a_f,a_g)>1} Σ peso·peso·H^maj             ((6.13) com (9.3))
  Enp   = Σ_{mdc(a_f,a_g)=1} Σ_{não primitivos} peso·peso·H^maj   (Lema 9.2(ii))

O QUE ESTÁ PROVADO (com as hipóteses escritas em cada enunciado)
  * `soma_q_unico` : para a, b coprimos, Σ_{q ≤ Qm} [A = aq][B = bq] = [bA = aB]  (1 ≤ A ≤ Qm).
  * `lema92i`      : a, b ímpares e coprimos, b(mn + 2) = a(rs + 2) ⟹ mdc(b, s) = mdc(a, n) = 1
                     (Lema 9.2(i) de Lichtman no deslocamento 2).
  * `par_coprimo`  : para mdc(a_f, a_g) = 1, Σ_q Tq f q·Tq g q = Σ_{P,P'} (peso·peso·H^maj
                     + [primitivo]·peso·peso·H^min − [não primitivo]·peso·peso·H^maj).
  * `decomposicao` : Σ_q (Σ_f Tq f q)² = Smaj + SminPrim + Eraw − Emaj − Enp.
  * `SY_eq`        : S_Y(q) de VazamentoBilinear = Σ_f Tq f q.

HIPÓTESES (não provadas aqui)
  * nenhuma além das escritas nos enunciados (tamanhos: x ≥ 1, λ_j ≥ ln 2, Y > 0, suporte de η em
    [1, 4], mn + 2 ≤ Qm na caixa).

DE ONDE VÊM AS HIPÓTESES
  * são as condições de Lichtman (6.1)–(6.2) e da partição η de (6.9).
-/
import H1Contagem
import Mathlib.Tactic

open Finset

namespace H1Lichtman

open CotaDoVazamento

/-- Os dados de uma caixa bilinear. -/
structure Dados where
  α : ℝ
  ζ : ℝ
  x : ℝ
  η : ℝ → ℝ
  J : Finset ℕ
  u₁ : ℕ
  v₁ : ℕ
  u₂ : ℕ
  v₂ : ℕ
  b : ℕ → ℝ
  Y : ℝ
  L : ℝ
  A₀ : ℝ

namespace Dados

variable (D : Dados)

def caixa : Finset (ℕ × ℕ) := Finset.Ioc D.u₁ D.v₁ ×ˢ Finset.Ioc D.u₂ D.v₂

noncomputable def peso (f : D.J → ℕ) (P : ℕ × ℕ) : ℝ :=
  D.η ((aProd f : ℝ) / D.Y) * nuZ (zz D.ζ D.x) P.1 * D.b P.2

noncomputable def Tq (f : D.J → ℕ) (q : ℕ) : ℝ :=
  ∑ P ∈ D.caixa, if P.1 * P.2 + 2 = aProd f * q then D.peso f P else 0

def tdet (f g : D.J → ℕ) (P P' : ℕ × ℕ) : ℤ :=
  (aProd g : ℤ) * ((P.1 * P.2 : ℕ) : ℤ) - (aProd f : ℤ) * ((P'.1 * P'.2 : ℕ) : ℤ)

noncomputable def pp (f g : D.J → ℕ) (P P' : ℕ × ℕ) : ℂ := ((D.peso f P * D.peso g P' : ℝ) : ℂ)

noncomputable def hmaj (f g : D.J → ℕ) (P P' : ℕ × ℕ) : ℂ :=
  Hmaj D.L D.A₀ D.Y (D.tdet f g P P') (aProd f) (aProd g)

noncomputable def hmin (f g : D.J → ℕ) (P P' : ℕ × ℕ) : ℂ :=
  Hmin D.L D.A₀ D.Y (D.tdet f g P P') (aProd f) (aProd g)

noncomputable def Smaj : ℂ :=
  ∑ f ∈ Afam D.α D.x D.J, ∑ g ∈ Afam D.α D.x D.J, ∑ P ∈ D.caixa, ∑ P' ∈ D.caixa,
    D.pp f g P P' * D.hmaj f g P P'

noncomputable def SminPrim : ℂ :=
  ∑ f ∈ Afam D.α D.x D.J, ∑ g ∈ Afam D.α D.x D.J,
    if Nat.Coprime (aProd f) (aProd g) then
      ∑ P ∈ D.caixa, ∑ P' ∈ D.caixa,
        (if Nat.Coprime (aProd g) P'.2 ∧ Nat.Coprime (aProd f) P.2 then
          D.pp f g P P' * D.hmin f g P P' else 0)
    else 0

noncomputable def Eraw (Qm : ℕ) : ℝ :=
  ∑ f ∈ Afam D.α D.x D.J, ∑ g ∈ Afam D.α D.x D.J,
    if Nat.Coprime (aProd f) (aProd g) then 0 else
      ∑ q ∈ Finset.Icc 1 Qm, D.Tq f q * D.Tq g q

noncomputable def Emaj : ℂ :=
  ∑ f ∈ Afam D.α D.x D.J, ∑ g ∈ Afam D.α D.x D.J,
    if Nat.Coprime (aProd f) (aProd g) then 0 else
      ∑ P ∈ D.caixa, ∑ P' ∈ D.caixa, D.pp f g P P' * D.hmaj f g P P'

noncomputable def Enp : ℂ :=
  ∑ f ∈ Afam D.α D.x D.J, ∑ g ∈ Afam D.α D.x D.J,
    if Nat.Coprime (aProd f) (aProd g) then
      ∑ P ∈ D.caixa, ∑ P' ∈ D.caixa,
        (if Nat.Coprime (aProd g) P'.2 ∧ Nat.Coprime (aProd f) P.2 then 0 else
          D.pp f g P P' * D.hmaj f g P P')
    else 0

end Dados

/-! ## 1. O cofator é único -/

theorem soma_q_unico (a b A B Qm : ℕ) (ha : 1 ≤ a) (hab : Nat.Coprime a b) (hA : 1 ≤ A)
    (hAQ : A ≤ Qm) :
    ∑ q ∈ Finset.Icc 1 Qm, (if A = a * q then (1 : ℝ) else 0) * (if B = b * q then 1 else 0)
      = if b * A = a * B then 1 else 0 := by
  by_cases h : b * A = a * B
  · rw [if_pos h]
    have hdvd : a ∣ b * A := ⟨B, h⟩
    obtain ⟨q₀, hq₀⟩ := hab.dvd_of_dvd_mul_left hdvd
    have hq₀1 : 1 ≤ q₀ := by
      rcases Nat.eq_zero_or_pos q₀ with h0 | h0
      · rw [h0, mul_zero] at hq₀; omega
      · exact h0
    have hq₀Q : q₀ ≤ Qm := by
      have : q₀ ≤ a * q₀ := Nat.le_mul_of_pos_left q₀ (by omega)
      omega
    have hB : B = b * q₀ := by
      have e : a * B = a * (b * q₀) := by rw [← h, hq₀]; ring
      exact Nat.eq_of_mul_eq_mul_left (by omega) e
    rw [Finset.sum_eq_single q₀]
    · rw [if_pos hq₀, if_pos hB, mul_one]
    · intro q _ hq
      have : A ≠ a * q := by
        intro hc
        apply hq
        have e : a * q = a * q₀ := by rw [← hc, hq₀]
        exact Nat.eq_of_mul_eq_mul_left (by omega) e
      rw [if_neg this, zero_mul]
    · intro hn; exact absurd (Finset.mem_Icc.mpr ⟨hq₀1, hq₀Q⟩) hn
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun q _ => ?_
    by_cases h1 : A = a * q
    · by_cases h2 : B = b * q
      · exfalso; apply h; rw [h1, h2]; ring
      · rw [if_neg h2, mul_zero]
    · rw [if_neg h1, zero_mul]

/-! ## 2. O Lema 9.2(i) no deslocamento 2 -/

theorem lema92i {a b m n r s : ℕ} (hab : Nat.Coprime a b) (ha : Odd a) (hb : Odd b)
    (h : b * (m * n + 2) = a * (r * s + 2)) : Nat.Coprime b s ∧ Nat.Coprime a n := by
  constructor
  · refine Nat.coprime_of_dvd fun p hp hpb hps => ?_
    have hpa : ¬ p ∣ a := by
      intro hpa
      have := Nat.dvd_gcd hpa hpb
      rw [hab] at this
      exact hp.one_lt.ne' (Nat.dvd_one.mp this)
    have h1 : p ∣ a * (r * s + 2) := h ▸ Dvd.dvd.mul_right hpb _
    have h2 : p ∣ r * s + 2 := (Nat.Prime.dvd_mul hp).mp h1 |>.resolve_left hpa
    have h3 : p ∣ r * s := Dvd.dvd.mul_left hps r
    have h4 : p ∣ 2 := (Nat.dvd_add_right h3).mp h2
    have h5 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h4
    rw [h5] at hpb
    exact (Nat.not_even_iff_odd.mpr hb) (even_iff_two_dvd.mpr hpb)
  · refine Nat.coprime_of_dvd fun p hp hpa hpn => ?_
    have hpb : ¬ p ∣ b := by
      intro hpb
      have := Nat.dvd_gcd hpa hpb
      rw [hab] at this
      exact hp.one_lt.ne' (Nat.dvd_one.mp this)
    have h1 : p ∣ b * (m * n + 2) := h.symm ▸ Dvd.dvd.mul_right hpa _
    have h2 : p ∣ m * n + 2 := (Nat.Prime.dvd_mul hp).mp h1 |>.resolve_left hpb
    have h3 : p ∣ m * n := Dvd.dvd.mul_left hpn m
    have h4 : p ∣ 2 := (Nat.dvd_add_right h3).mp h2
    have h5 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h4
    rw [h5] at hpa
    exact (Nat.not_even_iff_odd.mpr ha) (even_iff_two_dvd.mpr hpa)

/-! ## 3. A fase e a equação do cofator -/

theorem fase_tdet_zero_iff (D : Dados) (f g : D.J → ℕ) (P P' : ℕ × ℕ) :
    fase (D.tdet f g P P') (aProd f) (aProd g) = 0
      ↔ aProd g * (P.1 * P.2 + 2) = aProd f * (P'.1 * P'.2 + 2) := by
  unfold fase Dados.tdet
  constructor
  · intro h
    have : ((aProd g * (P.1 * P.2 + 2) : ℕ) : ℤ) = ((aProd f * (P'.1 * P'.2 + 2) : ℕ) : ℤ) := by
      push_cast; push_cast at h; linarith
    exact_mod_cast this
  · intro h
    have : ((aProd g * (P.1 * P.2 + 2) : ℕ) : ℤ) = ((aProd f * (P'.1 * P'.2 + 2) : ℕ) : ℤ) := by
      rw [h]
    push_cast at this ⊢
    linarith

/-! ## 4. O par coprimo -/

theorem prod_ite_ite (c1 c2 : Prop) [Decidable c1] [Decidable c2] (u v : ℝ) :
    (if c1 then u else 0) * (if c2 then v else 0)
      = u * v * ((if c1 then (1 : ℝ) else 0) * (if c2 then 1 else 0)) := by
  split_ifs <;> ring

theorem peso_ne_zero_suporte (D : Dados) (hY : 0 < D.Y) (hη : ∀ t, D.η t ≠ 0 → 1 ≤ t ∧ t ≤ 4)
    {f : D.J → ℕ} {P : ℕ × ℕ} (h : D.peso f P ≠ 0) :
    D.Y ≤ (aProd f : ℝ) ∧ (aProd f : ℝ) ≤ 4 * D.Y := by
  have hη0 : D.η ((aProd f : ℝ) / D.Y) ≠ 0 := by
    intro h0; apply h; unfold Dados.peso; rw [h0]; ring
  obtain ⟨h1, h2⟩ := hη _ hη0
  rw [le_div_iff₀ hY, one_mul] at h1
  rw [div_le_iff₀ hY] at h2
  exact ⟨h1, h2⟩

theorem par_coprimo (D : Dados) (hY : 0 < D.Y) (hη : ∀ t, D.η t ≠ 0 → 1 ≤ t ∧ t ≤ 4) (Qm : ℕ)
    (hQm : ∀ P ∈ D.caixa, P.1 * P.2 + 2 ≤ Qm) {f g : D.J → ℕ} (hf1 : 1 ≤ aProd f)
    (hC : Nat.Coprime (aProd f) (aProd g)) (hfo : Odd (aProd f)) (hgo : Odd (aProd g)) :
    ((∑ q ∈ Finset.Icc 1 Qm, D.Tq f q * D.Tq g q : ℝ) : ℂ)
      = ∑ P ∈ D.caixa, ∑ P' ∈ D.caixa, (D.pp f g P P' * D.hmaj f g P P'
          + (if Nat.Coprime (aProd g) P'.2 ∧ Nat.Coprime (aProd f) P.2 then
              D.pp f g P P' * D.hmin f g P P' else 0)
          - (if Nat.Coprime (aProd g) P'.2 ∧ Nat.Coprime (aProd f) P.2 then 0 else
              D.pp f g P P' * D.hmaj f g P P')) := by
  -- passo A: a soma em q
  have hA : ∑ q ∈ Finset.Icc 1 Qm, D.Tq f q * D.Tq g q
      = ∑ P ∈ D.caixa, ∑ P' ∈ D.caixa, D.peso f P * D.peso g P' *
          (if aProd g * (P.1 * P.2 + 2) = aProd f * (P'.1 * P'.2 + 2) then 1 else 0) := by
    unfold Dados.Tq
    simp_rw [Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun P hP => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun P' _ => ?_
    have e : ∀ q ∈ Finset.Icc 1 Qm,
        (if P.1 * P.2 + 2 = aProd f * q then D.peso f P else 0) *
          (if P'.1 * P'.2 + 2 = aProd g * q then D.peso g P' else 0)
        = D.peso f P * D.peso g P' * ((if P.1 * P.2 + 2 = aProd f * q then (1 : ℝ) else 0) *
            (if P'.1 * P'.2 + 2 = aProd g * q then 1 else 0)) :=
      fun q _ => prod_ite_ite _ _ _ _
    rw [Finset.sum_congr rfl e, ← Finset.mul_sum]
    congr 1
    exact soma_q_unico (aProd f) (aProd g) (P.1 * P.2 + 2) (P'.1 * P'.2 + 2) Qm hf1 hC
      (by omega) (hQm P hP)
  rw [hA]
  push_cast
  refine Finset.sum_congr rfl fun P _ => Finset.sum_congr rfl fun P' _ => ?_
  -- passo B: termo a termo
  have hppc : (D.peso f P : ℂ) * (D.peso g P' : ℂ) = D.pp f g P P' := by
    unfold Dados.pp; push_cast; ring
  have hcast : Complex.ofReal (if aProd g * (P.1 * P.2 + 2) = aProd f * (P'.1 * P'.2 + 2)
        then (1 : ℝ) else 0)
      = if fase (D.tdet f g P P') (aProd f) (aProd g) = 0 then (1 : ℂ) else 0 := by
    by_cases h : aProd g * (P.1 * P.2 + 2) = aProd f * (P'.1 * P'.2 + 2)
    · have h' := (fase_tdet_zero_iff D f g P P').mpr h
      simp [h, h']
    · have h' : ¬ fase (D.tdet f g P P') (aProd f) (aProd g) = 0 :=
        fun h'' => h ((fase_tdet_zero_iff D f g P P').mp h'')
      simp [h, h']
  rw [hcast, hppc]
  by_cases hz : D.peso f P * D.peso g P' = 0
  · have : D.pp f g P P' = 0 := by unfold Dados.pp; rw [hz]; simp
    rw [this]; split_ifs <;> simp
  · have hfP : D.peso f P ≠ 0 := fun h0 => hz (by rw [h0, zero_mul])
    have hgP : D.peso g P' ≠ 0 := fun h0 => hz (by rw [h0, mul_zero])
    obtain ⟨ha1, ha2⟩ := peso_ne_zero_suporte D hY hη hfP
    obtain ⟨hb1, hb2⟩ := peso_ne_zero_suporte D hY hη hgP
    have hbr := bruto_eq (L := D.L) (A₀ := D.A₀) hY (t := D.tdet f g P P')
      (a := (aProd f : ℤ)) (b := (aProd g : ℤ)) (by exact_mod_cast ha1) (by exact_mod_cast ha2)
      (by exact_mod_cast hb1) (by exact_mod_cast hb2)
    have e1 : D.hmaj f g P P' = Hmaj D.L D.A₀ D.Y (D.tdet f g P P') (aProd f) (aProd g) := rfl
    have e2 : D.hmin f g P P' = Hmin D.L D.A₀ D.Y (D.tdet f g P P') (aProd f) (aProd g) := rfl
    by_cases hprim : Nat.Coprime (aProd g) P'.2 ∧ Nat.Coprime (aProd f) P.2
    · rw [if_pos hprim, if_pos hprim, hbr, e1, e2]; ring
    · have hnf : fase (D.tdet f g P P') (aProd f) (aProd g) ≠ 0 := by
        intro h0
        exact hprim (lema92i hC hfo hgo ((fase_tdet_zero_iff D f g P P').mp h0))
      have hsum : Hmaj D.L D.A₀ D.Y (D.tdet f g P P') (aProd f) (aProd g)
          + Hmin D.L D.A₀ D.Y (D.tdet f g P P') (aProd f) (aProd g) = 0 := by
        rw [← hbr, if_neg hnf]
      rw [if_neg hprim, if_neg hprim, if_neg hnf, e1]
      ring

/-! ## 5. A decomposição -/

theorem SY_eq (D : Dados) (q : ℕ) :
    SY D.α D.ζ D.x D.η D.J D.u₁ D.v₁ D.u₂ D.v₂ D.b D.Y q
      = ∑ f ∈ Afam D.α D.x D.J, D.Tq f q := by
  unfold SY Dados.Tq Dados.caixa Dados.peso
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Finset.sum_product]

theorem decomposicao (D : Dados) (hlam : ∀ j ∈ D.J, Real.log 2 ≤ lam D.α D.x j)
    (hY : 0 < D.Y) (hη : ∀ t, D.η t ≠ 0 → 1 ≤ t ∧ t ≤ 4) (Qm : ℕ)
    (hQm : ∀ P ∈ D.caixa, P.1 * P.2 + 2 ≤ Qm) :
    ((∑ q ∈ Finset.Icc 1 Qm, (∑ f ∈ Afam D.α D.x D.J, D.Tq f q) ^ 2 : ℝ) : ℂ)
      = D.Smaj + D.SminPrim + (D.Eraw Qm : ℂ) - D.Emaj - D.Enp := by
  -- (Σ_f Tq)² = Σ_f Σ_g Tq Tq, e troca com Σ_q
  have h1 : ∑ q ∈ Finset.Icc 1 Qm, (∑ f ∈ Afam D.α D.x D.J, D.Tq f q) ^ 2
      = ∑ f ∈ Afam D.α D.x D.J, ∑ g ∈ Afam D.α D.x D.J,
          ∑ q ∈ Finset.Icc 1 Qm, D.Tq f q * D.Tq g q := by
    simp_rw [sq, Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Finset.sum_comm]
  rw [h1]
  push_cast
  unfold Dados.Smaj Dados.SminPrim Dados.Eraw Dados.Emaj Dados.Enp
  push_cast
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun f hf => Finset.sum_congr rfl fun g hg => ?_
  by_cases hC : Nat.Coprime (aProd f) (aProd g)
  · rw [if_pos hC, if_pos hC, if_pos hC, if_pos hC]
    have hf1 : 1 ≤ aProd f := aProd_pos hf
    have hpar := par_coprimo D hY hη Qm hQm hf1 hC (aProd_impar hlam hf) (aProd_impar hlam hg)
    push_cast at hpar
    rw [hpar]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    push_cast
    ring
  · rw [if_neg hC, if_neg hC, if_neg hC, if_neg hC]
    push_cast
    ring

end H1Lichtman

#print axioms H1Lichtman.soma_q_unico
#print axioms H1Lichtman.lema92i
#print axioms H1Lichtman.par_coprimo
#print axioms H1Lichtman.SY_eq
#print axioms H1Lichtman.decomposicao
