/-
# A energia de N em poucos intervalos unitários   (13/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 13/12/2026: "faça a etapa 1 em lean" e "sim, baixe os dois e continue". Sub-etapa 1.2
  (Proposição 8.2 de Lichtman a partir da 8.1). Este arquivo é a segunda estimativa de (5.6) em
  Lü–Wang–Wu (arXiv 2610.20242, Lema 5.2, (5.9)–(5.11)): a soma, sobre poucos intervalos unitários,
  de |N(t)|² num ponto de cada intervalo.

DEFINIÇÕES
  cotaE K N T s = N + s·(1 + 114·2^K·N^{1 − 2^{−(K+1)}}) + 8πN·(1 + log 2T).

O QUE ESTÁ PROVADO (com as hipóteses escritas em cada enunciado)
  * `soma_inv_sep`      : S 1-separado em [−T, T], t₁ ∈ S ⟹ Σ_{t₂ ≠ t₁} 1/|t₁ − t₂| ≤ 2(1 + log 2T).
  * `gram_cota`         : 1 ≤ |u| ≤ supK K N, N ≥ 64 ⟹ |Σ_{N<n≤2N} n^{−iu}| ≤ 1 + 4πN/|u| + 114·2^K·N^{1−2^{−(K+1)}}.
  * `energia`           : S 1-separado em [−T, T], 2T ≤ supK K N, A ⊆ (N, 2N] ⟹
                          Σ_{t ∈ S} |Σ_{n∈A} a(n) n^{−it}|² ≤ cotaE K N T |S| · Σ_{n∈A} |a(n)|².
  * `energia_intervalos`: um ponto c(k) ∈ [k, k + 1] em cada intervalo de um conjunto finito 𝓘 de
                          inteiros com |k| ≤ T ⟹ Σ_{k ∈ 𝓘} |N(c(k))|² ≤ 3·cotaE K N (T + 1) |𝓘| · Σ|a(n)|².

HIPÓTESES (não provadas aqui)
  * nenhuma além das escritas nos enunciados.

DE ONDE VÊM AS HIPÓTESES
  * não há hipóteses externas.
-/
import H1Zeta
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic

open Finset

namespace H1Lichtman

/-! ## 1. Somas harmônicas sobre pontos separados -/

theorem harm_real (M : ℕ) : ∑ j ∈ Icc 1 M, (1 : ℝ) / j ≤ 1 + Real.log M := by
  have h := harmonic_le_one_add_log M
  simp_rw [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at h
  simpa [one_div] using h

theorem soma_inv_injetiva (U : Finset ℝ) (d : ℝ → ℝ) {D : ℝ} (hD : 1 ≤ D)
    (hd1 : ∀ t ∈ U, 1 ≤ d t) (hdD : ∀ t ∈ U, d t ≤ D)
    (hinj : ∀ t ∈ U, ∀ s ∈ U, ⌊d t⌋₊ = ⌊d s⌋₊ → t = s) :
    ∑ t ∈ U, 1 / d t ≤ 1 + Real.log D := by
  set f : ℝ → ℕ := fun t => ⌊d t⌋₊ with hf
  have hf1 : ∀ t ∈ U, 1 ≤ f t := fun t ht => Nat.le_floor (by exact_mod_cast hd1 t ht)
  have hfD : ∀ t ∈ U, f t ≤ ⌊D⌋₊ := fun t ht => Nat.floor_mono (hdD t ht)
  have hle : ∀ t ∈ U, 1 / d t ≤ 1 / (f t : ℝ) := by
    intro t ht
    have h1 : (1 : ℝ) ≤ f t := by exact_mod_cast hf1 t ht
    exact one_div_le_one_div_of_le (by linarith) (Nat.floor_le (by linarith [hd1 t ht]))
  have hinj' : Set.InjOn f U := fun t ht s hs h => hinj t ht s hs h
  calc ∑ t ∈ U, 1 / d t ≤ ∑ t ∈ U, 1 / (f t : ℝ) := sum_le_sum hle
    _ = ∑ j ∈ U.image f, 1 / (j : ℝ) := (sum_image (f := fun j : ℕ => 1 / (j : ℝ)) hinj').symm
    _ ≤ ∑ j ∈ Icc 1 ⌊D⌋₊, 1 / (j : ℝ) := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro j hj
          rw [mem_image] at hj
          obtain ⟨t, ht, rfl⟩ := hj
          rw [mem_Icc]
          exact ⟨hf1 t ht, hfD t ht⟩
        · intro _ _ _; positivity
    _ ≤ 1 + Real.log ⌊D⌋₊ := harm_real _
    _ ≤ 1 + Real.log D := by
        have h0 : (0 : ℝ) < ⌊D⌋₊ := by exact_mod_cast Nat.floor_pos.mpr hD
        have := Real.log_le_log h0 (Nat.floor_le (by linarith))
        linarith

theorem floor_igual {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : ⌊a⌋₊ = ⌊b⌋₊) : |a - b| < 1 := by
  have h1 := Nat.floor_le ha
  have h2 := Nat.lt_floor_add_one a
  have h3 := Nat.floor_le hb
  have h4 := Nat.lt_floor_add_one b
  rw [h] at h1 h2
  rw [abs_lt]; constructor <;> linarith

/-- **Soma harmônica sobre pontos 1-separados.** -/
theorem soma_inv_sep (S : Finset ℝ) {T : ℝ} (hT : 1 ≤ 2 * T) (hS : ∀ t ∈ S, |t| ≤ T)
    (hsep : ∀ t₁ ∈ S, ∀ t₂ ∈ S, t₁ ≠ t₂ → 1 ≤ |t₁ - t₂|) {t₁ : ℝ} (ht₁ : t₁ ∈ S) :
    ∑ t₂ ∈ S.erase t₁, 1 / |t₁ - t₂| ≤ 2 * (1 + Real.log (2 * T)) := by
  rw [← sum_filter_add_sum_filter_not (S.erase t₁) (fun t => t₁ < t)]
  have hT1 := hS t₁ ht₁
  have hsepE : ∀ t ∈ S.erase t₁, 1 ≤ |t₁ - t| := by
    intro t ht
    rw [mem_erase] at ht
    exact hsep t₁ ht₁ t ht.2 (Ne.symm ht.1)
  have hdist : ∀ t ∈ S.erase t₁, |t₁ - t| ≤ 2 * T := by
    intro t ht
    have := hS t (mem_of_mem_erase ht)
    have h1 := abs_sub t₁ t
    linarith
  have parte1 : ∑ t ∈ (S.erase t₁).filter (fun t => t₁ < t), 1 / |t₁ - t| ≤ 1 + Real.log (2 * T) := by
    have e : ∀ t ∈ (S.erase t₁).filter (fun t => t₁ < t), 1 / |t₁ - t| = 1 / (t - t₁) := by
      intro t ht
      rw [mem_filter] at ht
      rw [abs_sub_comm, abs_of_pos (by linarith [ht.2])]
    rw [sum_congr rfl e]
    apply soma_inv_injetiva _ (fun t => t - t₁) hT
    · intro t ht
      rw [mem_filter] at ht
      have := hsepE t ht.1
      rwa [abs_sub_comm, abs_of_pos (by linarith [ht.2])] at this
    · intro t ht
      rw [mem_filter] at ht
      have := hdist t ht.1
      rwa [abs_sub_comm, abs_of_pos (by linarith [ht.2])] at this
    · intro t ht s hs h
      rw [mem_filter] at ht hs
      by_contra hne
      have h1 := floor_igual (by linarith [ht.2]) (by linarith [hs.2]) h
      have h2 := hsep t (mem_of_mem_erase ht.1) s (mem_of_mem_erase hs.1) hne
      have : t - t₁ - (s - t₁) = t - s := by ring
      rw [this] at h1
      linarith
  have parte2 : ∑ t ∈ (S.erase t₁).filter (fun t => ¬ t₁ < t), 1 / |t₁ - t| ≤ 1 + Real.log (2 * T) := by
    have hlt : ∀ t ∈ (S.erase t₁).filter (fun t => ¬ t₁ < t), t < t₁ := by
      intro t ht
      rw [mem_filter, mem_erase] at ht
      exact lt_of_le_of_ne (not_lt.mp ht.2) ht.1.1
    have e : ∀ t ∈ (S.erase t₁).filter (fun t => ¬ t₁ < t), 1 / |t₁ - t| = 1 / (t₁ - t) := by
      intro t ht
      rw [abs_of_pos (by linarith [hlt t ht])]
    rw [sum_congr rfl e]
    apply soma_inv_injetiva _ (fun t => t₁ - t) hT
    · intro t ht
      have := hsepE t (mem_filter.mp ht).1
      rwa [abs_of_pos (by linarith [hlt t ht])] at this
    · intro t ht
      have := hdist t (mem_filter.mp ht).1
      rwa [abs_of_pos (by linarith [hlt t ht])] at this
    · intro t ht s hs h
      by_contra hne
      have h1 := floor_igual (by linarith [hlt t ht]) (by linarith [hlt s hs]) h
      have h2 := hsep t (mem_of_mem_erase (mem_filter.mp ht).1) s
        (mem_of_mem_erase (mem_filter.mp hs).1) hne
      have : t₁ - t - (t₁ - s) = -(t - s) := by ring
      rw [this, abs_neg] at h1
      linarith
  linarith

/-! ## 2. A cota uniforme para `gram` -/

theorem gram_zero (N : ℕ) : gram (Ioc N (2 * N)) 0 = N := by
  unfold gram en
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, sum_const, Nat.card_Ioc,
    nsmul_eq_mul, mul_one]
  push_cast
  rw [show 2 * N - N = N by omega]

theorem gram_cota {K N : ℕ} (hK : 2 ≤ K) (hN : 64 ≤ N) {u : ℝ} (hu1 : 1 ≤ |u|)
    (hu2 : |u| ≤ supK K N) :
    ‖gram (Ioc N (2 * N)) u‖
      ≤ 1 + 4 * Real.pi * N / |u| + 114 * (2 : ℝ) ^ K * (N : ℝ) ^ (1 - ganhoK K) := by
  have hN1 : 1 ≤ N := by omega
  have hv : 0 < |u| := by linarith
  have e : ‖gram (Ioc N (2 * N)) u‖ = ‖gram (Ioc N (2 * N)) |u|‖ := by
    rcases le_or_gt 0 u with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h, norm_gram_neg]
  rw [e]
  have hB : 0 ≤ 114 * (2 : ℝ) ^ K * (N : ℝ) ^ (1 - ganhoK K) := by positivity
  have h4 : 0 ≤ 4 * Real.pi * N / |u| := by positivity
  by_cases hs : |u| ≤ Real.pi * N
  · have := gram_KL hN1 hv hs
    linarith
  · push Not at hs
    have := gram_grande hK hN hs.le hu2
    linarith

/-! ## 3. A energia -/

/-- A cota da energia. -/
noncomputable def cotaE (K N : ℕ) (T : ℝ) (s : ℕ) : ℝ :=
  N + s * (1 + 114 * (2 : ℝ) ^ K * (N : ℝ) ^ (1 - ganhoK K)) +
    8 * Real.pi * N * (1 + Real.log (2 * T))

theorem cotaE_mono {K N : ℕ} {T : ℝ} {s s' : ℕ} (h : s ≤ s') : cotaE K N T s ≤ cotaE K N T s' := by
  unfold cotaE
  have hB : 0 ≤ 1 + 114 * (2 : ℝ) ^ K * (N : ℝ) ^ (1 - ganhoK K) := by positivity
  have : (s : ℝ) ≤ s' := by exact_mod_cast h
  nlinarith

/-- **A energia de N em pontos 1-separados.** -/
theorem energia {K N : ℕ} (hK : 2 ≤ K) (hN : 64 ≤ N) {T : ℝ} (hT : 1 ≤ T)
    (hTK : 2 * T ≤ supK K N) (S : Finset ℝ) (hS : ∀ t ∈ S, |t| ≤ T)
    (hsep : ∀ t₁ ∈ S, ∀ t₂ ∈ S, t₁ ≠ t₂ → 1 ≤ |t₁ - t₂|)
    {A : Finset ℕ} (hA : A ⊆ Ioc N (2 * N)) (a : ℕ → ℂ) :
    ∑ t ∈ S, ‖dpol a A t‖ ^ 2 ≤ cotaE K N T S.card * ∑ n ∈ A, ‖a n‖ ^ 2 := by
  have hpi := Real.pi_pos
  have hlog : 0 ≤ Real.log (2 * T) := Real.log_nonneg (by linarith)
  have hB : 0 ≤ 114 * (2 : ℝ) ^ K * (N : ℝ) ^ (1 - ganhoK K) := by positivity
  apply dualidade S hA a (by unfold cotaE; positivity)
  intro t₁ ht₁
  rw [← add_sum_erase S _ ht₁, sub_self, gram_zero, Complex.norm_natCast]
  have hcada : ∀ t₂ ∈ S.erase t₁, ‖gram (Ioc N (2 * N)) (t₁ - t₂)‖
      ≤ (1 + 114 * (2 : ℝ) ^ K * (N : ℝ) ^ (1 - ganhoK K)) + 4 * Real.pi * N * (1 / |t₁ - t₂|) := by
    intro t₂ ht₂
    rw [mem_erase] at ht₂
    have h1 : 1 ≤ |t₁ - t₂| := hsep t₁ ht₁ t₂ ht₂.2 (Ne.symm ht₂.1)
    have h2 : |t₁ - t₂| ≤ supK K N := by
      have := hS t₁ ht₁; have := hS t₂ ht₂.2; have := abs_sub t₁ t₂
      linarith
    have := gram_cota hK hN h1 h2
    have e : 4 * Real.pi * N / |t₁ - t₂| = 4 * Real.pi * N * (1 / |t₁ - t₂|) := by ring
    linarith
  have hsum := sum_le_sum hcada
  rw [sum_add_distrib, sum_const, ← mul_sum, nsmul_eq_mul] at hsum
  have hinv := soma_inv_sep S (by linarith) hS hsep ht₁
  have hcard : ((S.erase t₁).card : ℝ) ≤ S.card := by
    exact_mod_cast card_erase_le
  have hfin : ((S.erase t₁).card : ℝ) * (1 + 114 * (2 : ℝ) ^ K * (N : ℝ) ^ (1 - ganhoK K))
      ≤ S.card * (1 + 114 * (2 : ℝ) ^ K * (N : ℝ) ^ (1 - ganhoK K)) :=
    mul_le_mul_of_nonneg_right hcard (by positivity)
  have h4 : 4 * Real.pi * N * ∑ t₂ ∈ S.erase t₁, 1 / |t₁ - t₂|
      ≤ 4 * Real.pi * N * (2 * (1 + Real.log (2 * T))) :=
    mul_le_mul_of_nonneg_left hinv (by positivity)
  unfold cotaE
  nlinarith

/-- **A energia em intervalos unitários**: um ponto em cada intervalo `[k, k + 1]`, `k ∈ 𝓘`. -/
theorem energia_intervalos {K N : ℕ} (hK : 2 ≤ K) (hN : 64 ≤ N) {T : ℝ} (hT : 1 ≤ T)
    (hTK : 2 * (T + 1) ≤ supK K N) (𝓘 : Finset ℤ) (h𝓘 : ∀ k ∈ 𝓘, |(k : ℝ)| ≤ T)
    (c : ℤ → ℝ) (hc : ∀ k ∈ 𝓘, (k : ℝ) ≤ c k ∧ c k ≤ k + 1)
    {A : Finset ℕ} (hA : A ⊆ Ioc N (2 * N)) (a : ℕ → ℂ) :
    ∑ k ∈ 𝓘, ‖dpol a A (c k)‖ ^ 2 ≤ 3 * cotaE K N (T + 1) 𝓘.card * ∑ n ∈ A, ‖a n‖ ^ 2 := by
  set r : ℤ → ℕ := fun k => (k % 3).toNat with hr
  have hmaps : ∀ k ∈ 𝓘, r k ∈ range 3 := by
    intro k _
    rw [mem_range]
    show (k % 3).toNat < 3
    have h1 := Int.emod_nonneg k (by norm_num : (3 : ℤ) ≠ 0)
    have h2 := Int.emod_lt_of_pos k (by norm_num : (0 : ℤ) < 3)
    omega
  rw [← sum_fiberwise_of_maps_to hmaps]
  have hE0 : 0 ≤ ∑ n ∈ A, ‖a n‖ ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hclasse : ∀ j ∈ range 3, ∑ k ∈ 𝓘.filter (fun k => r k = j), ‖dpol a A (c k)‖ ^ 2
      ≤ cotaE K N (T + 1) 𝓘.card * ∑ n ∈ A, ‖a n‖ ^ 2 := by
    intro j _
    set C := 𝓘.filter (fun k => r k = j) with hC
    -- dois inteiros distintos da mesma classe distam ≥ 3
    have hdist : ∀ k ∈ C, ∀ k' ∈ C, k ≠ k' → 3 ≤ |((k - k' : ℤ) : ℝ)| := by
      intro k hk k' hk' hne
      rw [hC, mem_filter] at hk hk'
      have hkk : k % 3 = k' % 3 := by
        have e1 := hk.2; have e2 := hk'.2
        simp only [hr] at e1 e2
        have a1 := Int.emod_nonneg k (by norm_num : (3 : ℤ) ≠ 0)
        have a2 := Int.emod_nonneg k' (by norm_num : (3 : ℤ) ≠ 0)
        omega
      have : 3 ≤ k - k' ∨ 3 ≤ k' - k := by omega
      rcases this with h | h
      · rw [abs_of_nonneg (by exact_mod_cast (by omega : (0 : ℤ) ≤ k - k'))]
        exact_mod_cast h
      · rw [abs_of_nonpos (by exact_mod_cast (by omega : k - k' ≤ (0 : ℤ)))]
        have : ((3 : ℤ) : ℝ) ≤ ((k' - k : ℤ) : ℝ) := by exact_mod_cast h
        push_cast at this ⊢; linarith
    have hsepC : ∀ k ∈ C, ∀ k' ∈ C, k ≠ k' → 2 ≤ |c k - c k'| := by
      intro k hk k' hk' hne
      have h3 := hdist k hk k' hk' hne
      have hck := hc k (mem_filter.mp hk).1
      have hck' := hc k' (mem_filter.mp hk').1
      push_cast at h3
      rcases le_or_gt 0 ((k : ℝ) - k') with h | h
      · rw [abs_of_nonneg h] at h3
        rw [abs_of_nonneg (by linarith)]; linarith
      · rw [abs_of_neg h] at h3
        rw [abs_of_neg (by linarith)]; linarith
    have hinj : Set.InjOn c C := by
      intro k hk k' hk' h
      by_contra hne
      have := hsepC k hk k' hk' hne
      rw [h, sub_self, abs_zero] at this
      linarith
    rw [← sum_image (f := fun t => ‖dpol a A t‖ ^ 2) hinj]
    have hcardC : (C.image c).card ≤ 𝓘.card :=
      card_image_le.trans (card_filter_le _ _)
    refine (energia hK hN (by linarith) hTK (C.image c) ?_ ?_ hA a).trans ?_
    · intro t ht
      rw [mem_image] at ht
      obtain ⟨k, hk, rfl⟩ := ht
      have hkT := h𝓘 k (mem_filter.mp hk).1
      have hck := hc k (mem_filter.mp hk).1
      rw [abs_le] at hkT ⊢
      constructor <;> linarith
    · intro t ht t' ht' hne
      rw [mem_image] at ht ht'
      obtain ⟨k, hk, rfl⟩ := ht
      obtain ⟨k', hk', rfl⟩ := ht'
      have hkk : k ≠ k' := by intro h; exact hne (by rw [h])
      have := hsepC k hk k' hk' hkk
      linarith
    · exact mul_le_mul_of_nonneg_right (cotaE_mono hcardC) hE0
  calc ∑ j ∈ range 3, ∑ k ∈ 𝓘.filter (fun k => r k = j), ‖dpol a A (c k)‖ ^ 2
      ≤ ∑ j ∈ range 3, cotaE K N (T + 1) 𝓘.card * ∑ n ∈ A, ‖a n‖ ^ 2 := sum_le_sum hclasse
    _ = 3 * cotaE K N (T + 1) 𝓘.card * ∑ n ∈ A, ‖a n‖ ^ 2 := by
        rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring

end H1Lichtman

#print axioms H1Lichtman.soma_inv_sep
#print axioms H1Lichtman.gram_cota
#print axioms H1Lichtman.energia
#print axioms H1Lichtman.energia_intervalos
