/-
# Contagens de divisores do Lema 6.2 de Lichtman, deslocamento 2   (13/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 13/12/2026: "faça a etapa 1 em lean" — formalizar as seções 6–11 de Lichtman
  (arXiv 2611.28392) no deslocamento 2, com a Proposição 8.1 e o Lema A.1 de Lü–Wang–Wu como
  hipóteses. Este arquivo: as contagens de divisores de (6.12) e do Lema 9.2(ii) de Lichtman.

DEFINIÇÕES
  τ(u) = número de divisores de u;  τ₄(u) = `tau4 u` (VazamentoTipoIBase) = #{(t₁,t₂,t₃) : t₁t₂t₃ | u}.
  triplasPeq u = {(t₁,t₂,t₃) divisores de u : t₁t₂t₃ | u, (t₁t₂t₃)⁴ ≤ u³}.
  triplasD D   = {(t₁,t₂,t₃) ∈ [1, D]³ : t₁t₂t₃ ≤ D}.

O QUE ESTÁ PROVADO (sem hipótese)
  * `tau_sq_le_tau4`   : τ(u)² ≤ τ₄(u).
  * `tau4_le_triplas`  : τ₄(u) ≤ 4·#triplasPeq u  (o maior dos quatro fatores é ≥ u^{1/4}).
  * `card_PA_dvd_le`   : para a ímpar ≥ 3 e d ≥ 1, #{1 ≤ q ≤ Q : d | aq − 2} ≤ Q/d + 2.
  * `soma_tau_sq_PA`   : para a ímpar ≥ 3, se (aq − 2)³ ≤ D⁴ para todo q ≤ Q,
                         Σ_{1≤q≤Q} τ(aq − 2)² ≤ 4·(Q·(1 + ln D)³ + 2·D·(1 + ln D)²).
  * `tau_mul_primo_le` : τ(p·u) ≤ 2·τ(u) para p primo.
  * `soma_tau_sq_le`   : Σ_{1≤k≤K} τ(k)² ≤ K·(1 + ln K)³.

HIPÓTESES (não provadas aqui)
  * nenhuma.

DE ONDE VÊM AS HIPÓTESES
  * não há hipóteses. As contagens são as de Lichtman, prova do Lema 6.2
    (τ² ≤ τ₄ ≤ 4·Σ_{d | u, d ≤ u^{3/4}} τ₃(d)), e prova do Lema 9.2(ii) (τ(pu) ≤ 2τ(u)).
-/
import VazamentoTipoIBase
import Mathlib.Tactic

open Finset

namespace H1Lichtman

open CotaDoVazamento

/-! ## 1. τ² ≤ τ₄ -/

theorem tau_sq_le_tau4 (u : ℕ) : (u.divisors.card) ^ 2 ≤ tau4 u := by
  set s := u.divisors ×ˢ u.divisors with hs
  set φ : ℕ × ℕ → ℕ × ℕ × ℕ :=
    fun d => (Nat.gcd d.1 d.2, d.1 / Nat.gcd d.1 d.2, d.2 / Nat.gcd d.1 d.2) with hφ
  have hinj : Set.InjOn φ s := by
    intro d _ e _ hde
    simp only [hφ, Prod.mk.injEq] at hde
    obtain ⟨hg, h1, h2⟩ := hde
    have hd1 : d.1 = Nat.gcd d.1 d.2 * (d.1 / Nat.gcd d.1 d.2) :=
      (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
    have hd2 : d.2 = Nat.gcd d.1 d.2 * (d.2 / Nat.gcd d.1 d.2) :=
      (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm
    have he1 : e.1 = Nat.gcd e.1 e.2 * (e.1 / Nat.gcd e.1 e.2) :=
      (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
    have he2 : e.2 = Nat.gcd e.1 e.2 * (e.2 / Nat.gcd e.1 e.2) :=
      (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm
    refine Prod.ext ?_ ?_
    · calc d.1 = Nat.gcd d.1 d.2 * (d.1 / Nat.gcd d.1 d.2) := hd1
        _ = Nat.gcd e.1 e.2 * (e.1 / Nat.gcd e.1 e.2) := by rw [h1, hg]
        _ = e.1 := he1.symm
    · calc d.2 = Nat.gcd d.1 d.2 * (d.2 / Nat.gcd d.1 d.2) := hd2
        _ = Nat.gcd e.1 e.2 * (e.2 / Nat.gcd e.1 e.2) := by rw [h2, hg]
        _ = e.2 := he2.symm
  have hcard : s.card = u.divisors.card ^ 2 := by rw [hs, Finset.card_product, sq]
  rw [← hcard, ← Finset.card_image_of_injOn hinj]
  unfold tau4
  apply Finset.card_le_card
  intro t ht
  obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp ht
  simp only [hs, Finset.mem_product, Nat.mem_divisors] at hd
  obtain ⟨⟨h1, hu0⟩, h2, -⟩ := hd
  have hg := Nat.gcd_dvd_left d.1 d.2
  have hg' := Nat.gcd_dvd_right d.1 d.2
  have hprod : Nat.gcd d.1 d.2 * (d.1 / Nat.gcd d.1 d.2) * (d.2 / Nat.gcd d.1 d.2)
      = Nat.lcm d.1 d.2 := by
    rw [Nat.mul_div_cancel' hg, Nat.lcm, Nat.mul_div_assoc _ hg']
  have hl : Nat.lcm d.1 d.2 ∣ u := Nat.lcm_dvd h1 h2
  simp only [hφ, Finset.mem_filter, Finset.mem_product, Nat.mem_divisors]
  refine ⟨⟨⟨hg.trans h1, hu0⟩, ⟨(Nat.div_dvd_of_dvd hg).trans h1, hu0⟩,
    ⟨(Nat.div_dvd_of_dvd hg').trans h2, hu0⟩⟩, ?_⟩
  rw [hprod]; exact hl

/-! ## 2. O maior dos quatro fatores -/

/-- As triplas de τ₄(u) com produto ≤ u^{3/4}. -/
def triplasPeq (u : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (u.divisors ×ˢ u.divisors ×ˢ u.divisors).filter
    (fun t => t.1 * t.2.1 * t.2.2 ∣ u ∧ (t.1 * t.2.1 * t.2.2) ^ 4 ≤ u ^ 3)

/-- Se `d·e = u > 0` e `u ≤ e⁴`, então `d⁴ ≤ u³`. -/
theorem quarta_le {d e u : ℕ} (hu : 0 < u) (hde : d * e = u) (he : u ≤ e ^ 4) :
    d ^ 4 ≤ u ^ 3 := by
  have h1 : d ^ 4 * u ≤ d ^ 4 * e ^ 4 := Nat.mul_le_mul_left _ he
  have h2 : d ^ 4 * e ^ 4 = u ^ 4 := by rw [← mul_pow, hde]
  have h3 : d ^ 4 * u ≤ u ^ 3 * u := by
    calc d ^ 4 * u ≤ d ^ 4 * e ^ 4 := h1
      _ = u ^ 4 := h2
      _ = u ^ 3 * u := by ring
  exact Nat.le_of_mul_le_mul_right h3 hu

/-- Um dos quatro fatores de `u` tem quarta potência ≥ u. -/
theorem algum_grande {a b c e u : ℕ} (h : a * b * c * e = u) :
    u ≤ a ^ 4 ∨ u ≤ b ^ 4 ∨ u ≤ c ^ 4 ∨ u ≤ e ^ 4 := by
  by_contra hne
  simp only [not_or, not_le] at hne
  obtain ⟨ha, hb, hc, he⟩ := hne
  have hlt : (a * b * c * e) ^ 4 < u ^ 4 := by
    rw [mul_pow, mul_pow, mul_pow]
    calc a ^ 4 * b ^ 4 * c ^ 4 * e ^ 4 < u * u * u * u :=
          mul_lt_mul'' (mul_lt_mul'' (mul_lt_mul'' ha hb (Nat.zero_le _) (Nat.zero_le _)) hc
            (Nat.zero_le _) (Nat.zero_le _)) he (Nat.zero_le _) (Nat.zero_le _)
      _ = u ^ 4 := by ring
  rw [h] at hlt
  exact lt_irrefl _ hlt

theorem mem_triplasPeq {a b c e u : ℕ} (hu : 0 < u) (h : a * b * c * e = u) (he : u ≤ e ^ 4) :
    (a, b, c) ∈ triplasPeq u := by
  have hdvd : a * b * c ∣ u := Dvd.intro e h
  simp only [triplasPeq, Finset.mem_filter, Finset.mem_product, Nat.mem_divisors]
  refine ⟨⟨⟨?_, hu.ne'⟩, ⟨?_, hu.ne'⟩, ⟨?_, hu.ne'⟩⟩, hdvd, quarta_le hu h he⟩
  · exact Dvd.intro (b * c * e) (by rw [← h]; ring)
  · exact Dvd.intro (a * c * e) (by rw [← h]; ring)
  · exact Dvd.intro (a * b * e) (by rw [← h]; ring)

theorem card_le_triplas {S : Finset (ℕ × ℕ × ℕ)} {u : ℕ} (ψ : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ)
    (hmaps : ∀ t ∈ S, ψ t ∈ triplasPeq u) (hinj : Set.InjOn ψ S) :
    S.card ≤ (triplasPeq u).card := by
  rw [← Finset.card_image_of_injOn hinj]
  apply Finset.card_le_card
  intro y hy
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hy
  exact hmaps t ht

theorem tau4_le_triplas (u : ℕ) : tau4 u ≤ 4 * (triplasPeq u).card := by
  rcases Nat.eq_zero_or_pos u with rfl | hu
  · simp [tau4]
  set F := (u.divisors ×ˢ u.divisors ×ˢ u.divisors).filter
    (fun t => t.1 * t.2.1 * t.2.2 ∣ u) with hF
  have hquarto : ∀ t ∈ F, t.1 * t.2.1 * t.2.2 * (u / (t.1 * t.2.1 * t.2.2)) = u := by
    intro t ht
    exact Nat.mul_div_cancel' (Finset.mem_filter.mp ht).2
  -- fatores positivos
  have hpos : ∀ t ∈ F, 0 < t.1 ∧ 0 < t.2.1 ∧ 0 < t.2.2 ∧ 0 < u / (t.1 * t.2.1 * t.2.2) := by
    intro t ht
    have h := hquarto t ht
    have hne : t.1 * t.2.1 * t.2.2 * (u / (t.1 * t.2.1 * t.2.2)) ≠ 0 := by rw [h]; exact hu.ne'
    simp only [ne_eq, mul_eq_zero, not_or] at hne
    exact ⟨Nat.pos_of_ne_zero hne.1.1.1, Nat.pos_of_ne_zero hne.1.1.2,
      Nat.pos_of_ne_zero hne.1.2, Nat.pos_of_ne_zero hne.2⟩
  set F1 := F.filter (fun t => u ≤ t.1 ^ 4) with hF1
  set F2 := F.filter (fun t => u ≤ t.2.1 ^ 4) with hF2
  set F3 := F.filter (fun t => u ≤ t.2.2 ^ 4) with hF3
  set F4 := F.filter (fun t => u ≤ (u / (t.1 * t.2.1 * t.2.2)) ^ 4) with hF4
  have hcov : F ⊆ F1 ∪ F2 ∪ F3 ∪ F4 := by
    intro t ht
    have hg := algum_grande (hquarto t ht)
    simp only [Finset.mem_union, hF1, hF2, hF3, hF4, Finset.mem_filter]
    rcases hg with h | h | h | h
    · exact Or.inl (Or.inl (Or.inl ⟨ht, h⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨ht, h⟩))
    · exact Or.inl (Or.inr ⟨ht, h⟩)
    · exact Or.inr ⟨ht, h⟩
  -- caso 4: a própria tripla
  have c4 : F4.card ≤ (triplasPeq u).card := by
    apply card_le_triplas id
    · intro t ht
      obtain ⟨htF, h4⟩ := Finset.mem_filter.mp ht
      exact mem_triplasPeq hu (hquarto t htF) h4
    · intro t _ s _ h; exact h
  -- caso 1: troca t₁ pelo quarto fator
  have c1 : F1.card ≤ (triplasPeq u).card := by
    apply card_le_triplas (fun t => (u / (t.1 * t.2.1 * t.2.2), t.2.1, t.2.2))
    · intro t ht
      obtain ⟨htF, h1⟩ := Finset.mem_filter.mp ht
      have hq := hquarto t htF
      refine mem_triplasPeq hu ?_ h1
      calc u / (t.1 * t.2.1 * t.2.2) * t.2.1 * t.2.2 * t.1
          = t.1 * t.2.1 * t.2.2 * (u / (t.1 * t.2.1 * t.2.2)) := by ring
        _ = u := hq
    · intro t ht s hs h
      obtain ⟨htF, -⟩ := Finset.mem_filter.mp ht
      obtain ⟨hsF, -⟩ := Finset.mem_filter.mp hs
      simp only [Prod.mk.injEq] at h
      obtain ⟨h4, h2, h3⟩ := h
      have ht' := hquarto t htF
      have hs' := hquarto s hsF
      obtain ⟨-, ht2, ht3, ht4⟩ := hpos t htF
      have hm : t.1 * (t.2.1 * t.2.2 * (u / (t.1 * t.2.1 * t.2.2)))
          = s.1 * (t.2.1 * t.2.2 * (u / (t.1 * t.2.1 * t.2.2))) := by
        calc t.1 * (t.2.1 * t.2.2 * (u / (t.1 * t.2.1 * t.2.2)))
            = t.1 * t.2.1 * t.2.2 * (u / (t.1 * t.2.1 * t.2.2)) := by ring
          _ = u := ht'
          _ = s.1 * s.2.1 * s.2.2 * (u / (s.1 * s.2.1 * s.2.2)) := hs'.symm
          _ = s.1 * (t.2.1 * t.2.2 * (u / (t.1 * t.2.1 * t.2.2))) := by
              rw [← h4, ← h2, ← h3]; ring
      have h1' : t.1 = s.1 := Nat.eq_of_mul_eq_mul_right (by positivity) hm
      exact Prod.ext h1' (Prod.ext h2 h3)
  -- caso 2: troca t₂ pelo quarto fator
  have c2 : F2.card ≤ (triplasPeq u).card := by
    apply card_le_triplas (fun t => (t.1, u / (t.1 * t.2.1 * t.2.2), t.2.2))
    · intro t ht
      obtain ⟨htF, h2⟩ := Finset.mem_filter.mp ht
      have hq := hquarto t htF
      refine mem_triplasPeq hu ?_ h2
      calc t.1 * (u / (t.1 * t.2.1 * t.2.2)) * t.2.2 * t.2.1
          = t.1 * t.2.1 * t.2.2 * (u / (t.1 * t.2.1 * t.2.2)) := by ring
        _ = u := hq
    · intro t ht s hs h
      obtain ⟨htF, -⟩ := Finset.mem_filter.mp ht
      obtain ⟨hsF, -⟩ := Finset.mem_filter.mp hs
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, h4, h3⟩ := h
      have ht' := hquarto t htF
      have hs' := hquarto s hsF
      obtain ⟨ht1, -, ht3, ht4⟩ := hpos t htF
      have hm : t.2.1 * (t.1 * t.2.2 * (u / (t.1 * t.2.1 * t.2.2)))
          = s.2.1 * (t.1 * t.2.2 * (u / (t.1 * t.2.1 * t.2.2))) := by
        calc t.2.1 * (t.1 * t.2.2 * (u / (t.1 * t.2.1 * t.2.2)))
            = t.1 * t.2.1 * t.2.2 * (u / (t.1 * t.2.1 * t.2.2)) := by ring
          _ = u := ht'
          _ = s.1 * s.2.1 * s.2.2 * (u / (s.1 * s.2.1 * s.2.2)) := hs'.symm
          _ = s.2.1 * (t.1 * t.2.2 * (u / (t.1 * t.2.1 * t.2.2))) := by
              rw [← h4, ← h1, ← h3]; ring
      have h2' : t.2.1 = s.2.1 := Nat.eq_of_mul_eq_mul_right (by positivity) hm
      exact Prod.ext h1 (Prod.ext h2' h3)
  -- caso 3: troca t₃ pelo quarto fator
  have c3 : F3.card ≤ (triplasPeq u).card := by
    apply card_le_triplas (fun t => (t.1, t.2.1, u / (t.1 * t.2.1 * t.2.2)))
    · intro t ht
      obtain ⟨htF, h3⟩ := Finset.mem_filter.mp ht
      have hq := hquarto t htF
      refine mem_triplasPeq hu ?_ h3
      calc t.1 * t.2.1 * (u / (t.1 * t.2.1 * t.2.2)) * t.2.2
          = t.1 * t.2.1 * t.2.2 * (u / (t.1 * t.2.1 * t.2.2)) := by ring
        _ = u := hq
    · intro t ht s hs h
      obtain ⟨htF, -⟩ := Finset.mem_filter.mp ht
      obtain ⟨hsF, -⟩ := Finset.mem_filter.mp hs
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, h2, h4⟩ := h
      have ht' := hquarto t htF
      have hs' := hquarto s hsF
      obtain ⟨ht1, ht2, -, ht4⟩ := hpos t htF
      have hm : t.2.2 * (t.1 * t.2.1 * (u / (t.1 * t.2.1 * t.2.2)))
          = s.2.2 * (t.1 * t.2.1 * (u / (t.1 * t.2.1 * t.2.2))) := by
        calc t.2.2 * (t.1 * t.2.1 * (u / (t.1 * t.2.1 * t.2.2)))
            = t.1 * t.2.1 * t.2.2 * (u / (t.1 * t.2.1 * t.2.2)) := by ring
          _ = u := ht'
          _ = s.1 * s.2.1 * s.2.2 * (u / (s.1 * s.2.1 * s.2.2)) := hs'.symm
          _ = s.2.2 * (t.1 * t.2.1 * (u / (t.1 * t.2.1 * t.2.2))) := by
              rw [← h4, ← h1, ← h2]; ring
      have h3' : t.2.2 = s.2.2 := Nat.eq_of_mul_eq_mul_right (by positivity) hm
      exact Prod.ext h1 (Prod.ext h2 h3')
  have htau : tau4 u = F.card := by rw [hF]; rfl
  calc tau4 u = F.card := htau
    _ ≤ (F1 ∪ F2 ∪ F3 ∪ F4).card := Finset.card_le_card hcov
    _ ≤ F1.card + F2.card + F3.card + F4.card := by
        refine (Finset.card_union_le _ _).trans ?_
        refine Nat.add_le_add_right ((Finset.card_union_le _ _).trans ?_) _
        exact Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ ≤ 4 * (triplasPeq u).card := by omega

/-! ## 3. Progressões a·q − 2 -/

/-- `#{1 ≤ q ≤ Q : d | aq − 2} ≤ Q/d + 2` para `a` ímpar. -/
theorem card_PA_dvd_le (a Q d : ℕ) (ha : Odd a) (ha3 : 3 ≤ a) (hd : 1 ≤ d) :
    (((Finset.Icc 1 Q).filter (fun q => d ∣ a * q - 2)).card : ℝ) ≤ (Q : ℝ) / d + 2 := by
  rcases ((Finset.Icc 1 Q).filter (fun q => d ∣ a * q - 2)).eq_empty_or_nonempty with
    hE | ⟨q₀, hq₀⟩
  · rw [hE, Finset.card_empty, Nat.cast_zero]; positivity
  have hq0 := Finset.mem_filter.mp hq₀
  have hq01 : 1 ≤ q₀ := (Finset.mem_Icc.mp hq0.1).1
  have hgcd : Nat.gcd d a = 1 := by
    have h1 : Nat.gcd d a ∣ a * q₀ - 2 := (Nat.gcd_dvd_left d a).trans hq0.2
    have h2 : Nat.gcd d a ∣ a * q₀ := (Nat.gcd_dvd_right d a).trans (dvd_mul_right a q₀)
    have hle : 2 ≤ a * q₀ := by
      calc 2 ≤ 3 * 1 := by norm_num
        _ ≤ a * q₀ := Nat.mul_le_mul ha3 hq01
    have h3 : Nat.gcd d a ∣ 2 := by
      have := Nat.dvd_sub h2 h1
      rwa [Nat.sub_sub_self hle] at this
    have h4 : Odd (Nat.gcd d a) := ha.of_dvd_nat (Nat.gcd_dvd_right d a)
    rcases (Nat.dvd_prime Nat.prime_two).mp h3 with h | h
    · exact h
    · rw [h] at h4; exact absurd h4 (by decide)
  have hset : (Finset.Icc 1 Q).filter (fun q => d ∣ a * q - 2)
      ⊆ (Finset.Ioc 0 Q).filter (fun q => d ∣ a * q + (2 * d - 2)) := by
    intro q hq
    obtain ⟨hqI, hqd⟩ := Finset.mem_filter.mp hq
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hqI).1
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, (Finset.mem_Icc.mp hqI).2⟩, ?_⟩
    have hle : 2 ≤ a * q := by
      calc 2 ≤ 3 * 1 := by norm_num
        _ ≤ a * q := Nat.mul_le_mul ha3 hq1
    have e : a * q + (2 * d - 2) = (a * q - 2) + d * 2 := by
      generalize a * q = w at hle ⊢
      omega
    rw [e]
    exact dvd_add hqd (dvd_mul_right d 2)
  have hc := card_dvd_mul_add_le 0 Q d a (2 * d - 2) (by omega)
  rw [hgcd] at hc
  simp only [Nat.sub_zero, Nat.cast_one, mul_one] at hc
  calc (((Finset.Icc 1 Q).filter (fun q => d ∣ a * q - 2)).card : ℝ)
      ≤ (((Finset.Ioc 0 Q).filter (fun q => d ∣ a * q + (2 * d - 2))).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hset
    _ ≤ (Q : ℝ) / d + 2 := hc

/-! ## 4. Soma harmônica tripla -/

/-- As triplas de `[1, D]³` com produto ≤ D. -/
def triplasD (D : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Finset.Icc 1 D ×ˢ Finset.Icc 1 D ×ˢ Finset.Icc 1 D).filter (fun t => t.1 * t.2.1 * t.2.2 ≤ D)

theorem soma_harm_nonneg (D : ℕ) : 0 ≤ ∑ i ∈ Finset.Icc 1 D, (1 / (i : ℝ)) :=
  Finset.sum_nonneg (fun _ _ => by positivity)

theorem soma_inv_triplasD (D : ℕ) :
    ∑ t ∈ triplasD D, (1 / ((t.1 * t.2.1 * t.2.2 : ℕ) : ℝ)) ≤ (1 + Real.log D) ^ 3 := by
  set H := ∑ i ∈ Finset.Icc 1 D, (1 / (i : ℝ)) with hH
  have hsub : triplasD D ⊆ Finset.Icc 1 D ×ˢ Finset.Icc 1 D ×ˢ Finset.Icc 1 D :=
    Finset.filter_subset _ _
  have e1 : ∀ i j k : ℕ, (1 / ((i * j * k : ℕ) : ℝ)) = (1 / (i : ℝ)) * ((1 / (j : ℝ)) * (1 / (k : ℝ))) := by
    intro i j k; push_cast; rw [one_div, one_div, one_div, one_div, mul_inv, mul_inv]; ring
  calc ∑ t ∈ triplasD D, (1 / ((t.1 * t.2.1 * t.2.2 : ℕ) : ℝ))
      ≤ ∑ t ∈ Finset.Icc 1 D ×ˢ Finset.Icc 1 D ×ˢ Finset.Icc 1 D,
          (1 / ((t.1 * t.2.1 * t.2.2 : ℕ) : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = ∑ i ∈ Finset.Icc 1 D, ∑ j ∈ Finset.Icc 1 D, ∑ k ∈ Finset.Icc 1 D,
          (1 / (i : ℝ)) * ((1 / (j : ℝ)) * (1 / (k : ℝ))) := by
        rw [Finset.sum_product]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_product]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
        exact e1 i j k
    _ = H * (H * H) := by
        rw [hH, Finset.sum_mul_sum, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
    _ ≤ (1 + Real.log D) * ((1 + Real.log D) * (1 + Real.log D)) := by
        have h := harm_le D
        have h0 := soma_harm_nonneg D
        have hl : 0 ≤ 1 + Real.log D := by have := log_nonneg_nat D; linarith
        exact mul_le_mul h (mul_le_mul h h h0 hl) (by positivity) hl
    _ = (1 + Real.log D) ^ 3 := by ring

theorem card_triplasD_le (D : ℕ) :
    ((triplasD D).card : ℝ) ≤ (D : ℝ) * (1 + Real.log D) ^ 2 := by
  set H := ∑ i ∈ Finset.Icc 1 D, (1 / (i : ℝ)) with hH
  have hcard : ((triplasD D).card : ℝ)
      = ∑ i ∈ Finset.Icc 1 D, ∑ j ∈ Finset.Icc 1 D,
          (((Finset.Icc 1 D).filter (fun k => i * j * k ≤ D)).card : ℝ) := by
    unfold triplasD
    rw [Finset.card_filter]
    push_cast
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.card_filter]
    push_cast
    rfl
  have hfib : ∀ i ∈ Finset.Icc 1 D, ∀ j ∈ Finset.Icc 1 D,
      (((Finset.Icc 1 D).filter (fun k => i * j * k ≤ D)).card : ℝ)
        ≤ (D : ℝ) * ((1 / (i : ℝ)) * (1 / (j : ℝ))) := by
    intro i hi j hj
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hij : 0 < i * j := Nat.mul_pos hi1 hj1
    have hsub : (Finset.Icc 1 D).filter (fun k => i * j * k ≤ D) ⊆ Finset.Icc 1 (D / (i * j)) := by
      intro k hk
      obtain ⟨hkI, hkD⟩ := Finset.mem_filter.mp hk
      refine Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hkI).1, ?_⟩
      rw [Nat.le_div_iff_mul_le hij]
      calc k * (i * j) = i * j * k := by ring
        _ ≤ D := hkD
    have h1 : (((Finset.Icc 1 D).filter (fun k => i * j * k ≤ D)).card : ℝ) ≤ ((D / (i * j) : ℕ) : ℝ) := by
      have := Finset.card_le_card hsub
      rw [Nat.card_Icc, Nat.add_sub_cancel] at this
      exact_mod_cast this
    have h2 : ((D / (i * j) : ℕ) : ℝ) ≤ (D : ℝ) / ((i * j : ℕ) : ℝ) := Nat.cast_div_le
    have h3 : (D : ℝ) / ((i * j : ℕ) : ℝ) = (D : ℝ) * ((1 / (i : ℝ)) * (1 / (j : ℝ))) := by
      push_cast; field_simp
    linarith
  calc ((triplasD D).card : ℝ)
      = ∑ i ∈ Finset.Icc 1 D, ∑ j ∈ Finset.Icc 1 D,
          (((Finset.Icc 1 D).filter (fun k => i * j * k ≤ D)).card : ℝ) := hcard
    _ ≤ ∑ i ∈ Finset.Icc 1 D, ∑ j ∈ Finset.Icc 1 D, (D : ℝ) * ((1 / (i : ℝ)) * (1 / (j : ℝ))) :=
        Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => hfib i hi j hj
    _ = (D : ℝ) * (H * H) := by
        rw [hH, Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
    _ ≤ (D : ℝ) * ((1 + Real.log D) * (1 + Real.log D)) := by
        have h := harm_le D
        have h0 := soma_harm_nonneg D
        have hl : 0 ≤ 1 + Real.log D := by have := log_nonneg_nat D; linarith
        exact mul_le_mul_of_nonneg_left (mul_le_mul h h h0 hl) (Nat.cast_nonneg D)
    _ = (D : ℝ) * (1 + Real.log D) ^ 2 := by ring

/-! ## 5. A média de τ² na progressão a·q − 2 -/

theorem triplasPeq_sub {u D : ℕ} (hu : 0 < u) (huD : u ^ 3 ≤ D ^ 4) :
    triplasPeq u ⊆ (triplasD D).filter (fun t => t.1 * t.2.1 * t.2.2 ∣ u) := by
  intro t ht
  simp only [triplasPeq, Finset.mem_filter, Finset.mem_product, Nat.mem_divisors] at ht
  obtain ⟨⟨⟨h1, -⟩, ⟨h2, -⟩, ⟨h3, -⟩⟩, hdvd, h4⟩ := ht
  have hp1 : 0 < t.1 := Nat.pos_of_dvd_of_pos h1 hu
  have hp2 : 0 < t.2.1 := Nat.pos_of_dvd_of_pos h2 hu
  have hp3 : 0 < t.2.2 := Nat.pos_of_dvd_of_pos h3 hu
  have hprodD : t.1 * t.2.1 * t.2.2 ≤ D := by
    have : (t.1 * t.2.1 * t.2.2) ^ 4 ≤ D ^ 4 := h4.trans huD
    exact (Nat.pow_le_pow_iff_left (by norm_num)).mp this
  have hle1 : t.1 ≤ t.1 * t.2.1 * t.2.2 := by
    calc t.1 = t.1 * 1 * 1 := by ring
      _ ≤ t.1 * t.2.1 * t.2.2 := Nat.mul_le_mul (Nat.mul_le_mul_left _ hp2) hp3
  have hle2 : t.2.1 ≤ t.1 * t.2.1 * t.2.2 := by
    calc t.2.1 = 1 * t.2.1 * 1 := by ring
      _ ≤ t.1 * t.2.1 * t.2.2 := Nat.mul_le_mul (Nat.mul_le_mul_right _ hp1) hp3
  have hle3 : t.2.2 ≤ t.1 * t.2.1 * t.2.2 := by
    calc t.2.2 = 1 * 1 * t.2.2 := by ring
      _ ≤ t.1 * t.2.1 * t.2.2 := Nat.mul_le_mul (Nat.mul_le_mul hp1 hp2) le_rfl
  simp only [triplasD, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  exact ⟨⟨⟨⟨hp1, hle1.trans hprodD⟩, ⟨hp2, hle2.trans hprodD⟩, ⟨hp3, hle3.trans hprodD⟩⟩,
    hprodD⟩, hdvd⟩

/-- **(6.12) de Lichtman no deslocamento 2**: a média de τ² na progressão a·q − 2. -/
theorem soma_tau_sq_PA (a Q D : ℕ) (ha : Odd a) (ha3 : 3 ≤ a)
    (hU : ∀ q ∈ Finset.Icc 1 Q, (a * q - 2) ^ 3 ≤ D ^ 4) :
    ∑ q ∈ Finset.Icc 1 Q, (((a * q - 2).divisors.card : ℕ) : ℝ) ^ 2
      ≤ 4 * ((Q : ℝ) * (1 + Real.log D) ^ 3 + 2 * D * (1 + Real.log D) ^ 2) := by
  -- passo 1: τ² ≤ 4·#triplas com produto ≤ D que dividem aq − 2
  have hpasso : ∀ q ∈ Finset.Icc 1 Q, (((a * q - 2).divisors.card : ℕ) : ℝ) ^ 2
      ≤ 4 * (((triplasD D).filter (fun t => t.1 * t.2.1 * t.2.2 ∣ a * q - 2)).card : ℝ) := by
    intro q hq
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    have hupos : 0 < a * q - 2 := by
      have : 3 ≤ a * q := by
        calc 3 = 3 * 1 := by norm_num
          _ ≤ a * q := Nat.mul_le_mul ha3 hq1
      omega
    have h1 := tau_sq_le_tau4 (a * q - 2)
    have h2 := tau4_le_triplas (a * q - 2)
    have h3 := Finset.card_le_card (triplasPeq_sub hupos (hU q hq))
    have : ((a * q - 2).divisors.card) ^ 2
        ≤ 4 * ((triplasD D).filter (fun t => t.1 * t.2.1 * t.2.2 ∣ a * q - 2)).card := by
      calc ((a * q - 2).divisors.card) ^ 2 ≤ tau4 (a * q - 2) := h1
        _ ≤ 4 * (triplasPeq (a * q - 2)).card := h2
        _ ≤ 4 * ((triplasD D).filter (fun t => t.1 * t.2.1 * t.2.2 ∣ a * q - 2)).card :=
            Nat.mul_le_mul_left 4 h3
    exact_mod_cast this
  -- passo 2: troca de somas
  have htroca : ∑ q ∈ Finset.Icc 1 Q,
      (((triplasD D).filter (fun t => t.1 * t.2.1 * t.2.2 ∣ a * q - 2)).card : ℝ)
      = ∑ t ∈ triplasD D,
          (((Finset.Icc 1 Q).filter (fun q => t.1 * t.2.1 * t.2.2 ∣ a * q - 2)).card : ℝ) := by
    simp only [Finset.card_filter]
    push_cast
    exact Finset.sum_comm
  -- passo 3: cada tripla conta ≤ Q/d + 2
  have hcada : ∀ t ∈ triplasD D,
      (((Finset.Icc 1 Q).filter (fun q => t.1 * t.2.1 * t.2.2 ∣ a * q - 2)).card : ℝ)
        ≤ (Q : ℝ) * (1 / ((t.1 * t.2.1 * t.2.2 : ℕ) : ℝ)) + 2 := by
    intro t ht
    simp only [triplasD, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at ht
    have hd : 1 ≤ t.1 * t.2.1 * t.2.2 :=
      Nat.mul_le_mul (Nat.mul_le_mul ht.1.1.1 ht.1.2.1.1) ht.1.2.2.1
    have := card_PA_dvd_le a Q (t.1 * t.2.1 * t.2.2) ha ha3 hd
    rw [mul_one_div]; exact this
  calc ∑ q ∈ Finset.Icc 1 Q, (((a * q - 2).divisors.card : ℕ) : ℝ) ^ 2
      ≤ ∑ q ∈ Finset.Icc 1 Q,
          4 * (((triplasD D).filter (fun t => t.1 * t.2.1 * t.2.2 ∣ a * q - 2)).card : ℝ) :=
        Finset.sum_le_sum hpasso
    _ = 4 * ∑ t ∈ triplasD D,
          (((Finset.Icc 1 Q).filter (fun q => t.1 * t.2.1 * t.2.2 ∣ a * q - 2)).card : ℝ) := by
        rw [← Finset.mul_sum, htroca]
    _ ≤ 4 * ∑ t ∈ triplasD D, ((Q : ℝ) * (1 / ((t.1 * t.2.1 * t.2.2 : ℕ) : ℝ)) + 2) := by
        gcongr with t ht
        exact hcada t ht
    _ = 4 * ((Q : ℝ) * ∑ t ∈ triplasD D, (1 / ((t.1 * t.2.1 * t.2.2 : ℕ) : ℝ))
          + 2 * ((triplasD D).card : ℝ)) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ 4 * ((Q : ℝ) * (1 + Real.log D) ^ 3 + 2 * D * (1 + Real.log D) ^ 2) := by
        have h1 := soma_inv_triplasD D
        have h2 := card_triplasD_le D
        have hQ : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
        nlinarith [mul_le_mul_of_nonneg_left h1 hQ]

/-! ## 6. τ(p·u) ≤ 2τ(u) e Σ τ² -/

theorem primo_dvd_de_nao_dvd {p d u : ℕ} (hp : p.Prime) (hdpu : d ∣ p * u) (hdu : ¬ d ∣ u) :
    p ∣ d := by
  by_contra hpd
  have hcop : Nat.Coprime d p := ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpd).symm
  exact hdu (hcop.dvd_of_dvd_mul_left hdpu)

theorem tau_mul_primo_le {p : ℕ} (hp : p.Prime) (u : ℕ) :
    (p * u).divisors.card ≤ 2 * u.divisors.card := by
  rcases Nat.eq_zero_or_pos u with rfl | hu
  · simp
  set ψ : ℕ → ℕ × ℕ := fun d => if d ∣ u then (d, 0) else (d / p, 1) with hψ
  have hmaps : ∀ d ∈ (p * u).divisors, ψ d ∈ u.divisors ×ˢ ({0, 1} : Finset ℕ) := by
    intro d hd
    have hdpu : d ∣ p * u := (Nat.mem_divisors.mp hd).1
    by_cases hdu : d ∣ u
    · have hψd : ψ d = (d, 0) := by
        show (if d ∣ u then (d, 0) else (d / p, 1)) = (d, 0)
        rw [if_pos hdu]
      rw [hψd]
      exact Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hdu, hu.ne'⟩, by simp⟩
    · obtain ⟨e, rfl⟩ := primo_dvd_de_nao_dvd hp hdpu hdu
      have he : e ∣ u := (Nat.mul_dvd_mul_iff_left hp.pos).mp hdpu
      have hψd : ψ (p * e) = (e, 1) := by
        show (if p * e ∣ u then (p * e, 0) else (p * e / p, 1)) = (e, 1)
        rw [if_neg hdu, Nat.mul_div_cancel_left e hp.pos]
      rw [hψd]
      exact Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨he, hu.ne'⟩, by simp⟩
  have hinj : Set.InjOn ψ (p * u).divisors := by
    intro d hd e he hde
    have hdpu : d ∣ p * u := (Nat.mem_divisors.mp hd).1
    have hepu : e ∣ p * u := (Nat.mem_divisors.mp he).1
    by_cases hdu : d ∣ u <;> by_cases heu : e ∣ u
    · simp only [hψ, hdu, heu, if_true, Prod.mk.injEq] at hde; exact hde.1
    · simp only [hψ, hdu, heu, if_true, if_false, Prod.mk.injEq] at hde; exact absurd hde.2 (by decide)
    · simp only [hψ, hdu, heu, if_true, if_false, Prod.mk.injEq] at hde; exact absurd hde.2 (by decide)
    · simp only [hψ, hdu, heu, if_false, Prod.mk.injEq] at hde
      obtain ⟨d', rfl⟩ := primo_dvd_de_nao_dvd hp hdpu hdu
      obtain ⟨e', rfl⟩ := primo_dvd_de_nao_dvd hp hepu heu
      rw [Nat.mul_div_cancel_left d' hp.pos, Nat.mul_div_cancel_left e' hp.pos] at hde
      rw [hde.1]
  calc (p * u).divisors.card ≤ (u.divisors ×ˢ ({0, 1} : Finset ℕ)).card := by
        rw [← Finset.card_image_of_injOn hinj]
        apply Finset.card_le_card
        intro y hy
        obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hy
        exact hmaps d hd
    _ = 2 * u.divisors.card := by rw [Finset.card_product]; simp; ring

theorem soma_tau_sq_le (K : ℕ) :
    ∑ k ∈ Finset.Icc 1 K, ((k.divisors.card : ℕ) : ℝ) ^ 2 ≤ (K : ℝ) * (1 + Real.log K) ^ 3 := by
  have h := soma_tau_quad K K
  have e : ∀ k ∈ Finset.Icc 1 K, k.divisors.filter (· ≤ K) = k.divisors := by
    intro k hk
    apply Finset.filter_true_of_mem
    intro d hd
    exact (Nat.divisor_le hd).trans (Finset.mem_Icc.mp hk).2
  calc ∑ k ∈ Finset.Icc 1 K, ((k.divisors.card : ℕ) : ℝ) ^ 2
      = ∑ k ∈ Finset.Icc 1 K, ((((k.divisors.filter (· ≤ K)).card : ℕ) : ℝ)) ^ 2 :=
        Finset.sum_congr rfl fun k hk => by rw [e k hk]
    _ ≤ _ := h

end H1Lichtman

#print axioms H1Lichtman.tau_sq_le_tau4
#print axioms H1Lichtman.tau4_le_triplas
#print axioms H1Lichtman.card_PA_dvd_le
#print axioms H1Lichtman.soma_tau_sq_PA
#print axioms H1Lichtman.tau_mul_primo_le
#print axioms H1Lichtman.soma_tau_sq_le
