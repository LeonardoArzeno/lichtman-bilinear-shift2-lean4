/-
# Tipo I do vazamento: ferramentas (Bombieri–Vinogradov para μ, progressões, Bonferroni)   (12/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 12/12/2026: "confira a parte com Λ e feche a cota do vazamento, em lean".
  Ferramentas para a Proposição 5.5 de Lichtman (arXiv 2611.28392) com o vazamento no lugar de μ(n+1).

DEFINIÇÕES
  tau4 m      : número de fatorações ordenadas m = a·b·c·d.
  BVMoebius   : para todo A > 0 existem B > 0 e K ≥ 0 tais que, para todo Y ≥ 2, todo Q ≤ √Y/(ln Y)^B
                e quaisquer escolhas de resíduos a(q) e cortes t(q) ≤ Y,
                    Σ_{q ≤ Q} τ₄(q)·|Σ_{n ≤ t(q), n ≡ a(q) (q)} μ(n)| ≤ K·Y/(ln Y)^A.
  Pz z        : primos ≤ z.

O QUE ESTÁ PROVADO (sem hipótese)
  * `aplica_BV`     : a forma de BVMoebius para somas sobre famílias de módulos com multiplicidade ≤ τ₄.
  * `classe_unica`  : as soluções de k·m ≡ 2 (Q), m ímpar, D | m formam uma classe módulo 2QD (k, Q, D ímpares).
  * `bonf_dvd`      : Bonferroni para "nenhum primo de U divide h", com divisores ∏T.
  * `esymm_le`      : Σ_{T ⊆ P, |T| = r} ∏_{p∈T} x_p ≤ (Σ_p x_p)^r / r!  (x ≥ 0).

HIPÓTESES (não provadas aqui)
  * `BVMoebius` é a hipótese do tipo I.

DE ONDE VÊM AS HIPÓTESES
  * BVMoebius: Lichtman 2611.28392, Lema 5.4, que ele tira de Murty–Vatwani (J. Ramanujan Math. Soc.
    33 (2018)), Proposição 3, com a cota de divisores. É o teorema de Bombieri–Vinogradov para μ
    (clássico); a PaperLib tem só a versão para ψ.
-/
import VazamentoTipoIIFinal
import Mathlib.Tactic

open Filter MostradoresEHLonga

namespace CotaDoVazamento

local notation "μ" => ArithmeticFunction.moebius

/-! ## 1. A hipótese de Bombieri–Vinogradov para μ -/

/-- `τ₄(m)`: número de fatorações ordenadas `m = a·b·c·d`. -/
def tau4 (m : ℕ) : ℕ :=
  ((m.divisors ×ˢ m.divisors ×ˢ m.divisors).filter (fun t => t.1 * t.2.1 * t.2.2 ∣ m)).card

/-- **Bombieri–Vinogradov para μ com peso τ₄** (Lichtman, Lema 5.4). -/
def BVMoebius : Prop :=
  ∀ A : ℝ, 0 < A → ∃ B K : ℝ, 0 < B ∧ 0 ≤ K ∧ ∀ Y : ℝ, 2 ≤ Y →
    ∀ Q : ℝ, Q ≤ Real.sqrt Y / (Real.log Y) ^ B →
    ∀ (a t : ℕ → ℕ), (∀ q, (t q : ℝ) ≤ Y) →
      ∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, (tau4 q : ℝ) *
        |∑ n ∈ (Finset.Icc 1 (t q)).filter (fun n => n % q = a q % q), ((μ n : ℤ) : ℝ)|
          ≤ K * Y / (Real.log Y) ^ A

/-- Uma família de triplas `(a, b, c)` com `2abc = m` e injetiva tem no máximo `τ₄(m)` elementos. -/
theorem card_le_tau4 {ι : Type*} (I : Finset ι) (f : ι → ℕ × ℕ × ℕ) (hinj : Set.InjOn f I)
    {m : ℕ} (hm : m ≠ 0) (hf : ∀ i ∈ I, 2 * ((f i).1 * (f i).2.1 * (f i).2.2) = m) :
    I.card ≤ tau4 m := by
  unfold tau4
  rw [← Finset.card_image_of_injOn hinj]
  apply Finset.card_le_card
  intro t ht
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ht
  have h := hf i hi
  have hd : (f i).1 * (f i).2.1 * (f i).2.2 ∣ m := ⟨2, by rw [← h]; ring⟩
  have h1 : (f i).1 ∣ m := (dvd_mul_right _ _ |>.trans (dvd_mul_right _ _)).trans hd
  have h2 : (f i).2.1 ∣ m := (dvd_mul_left _ _ |>.trans (dvd_mul_right _ _)).trans hd
  have h3 : (f i).2.2 ∣ m := (dvd_mul_left _ _).trans hd
  simp only [Finset.mem_filter, Finset.mem_product, Nat.mem_divisors]
  exact ⟨⟨⟨h1, hm⟩, ⟨h2, hm⟩, ⟨h3, hm⟩⟩, hd⟩

/-- **Aplicação de BVMoebius** a uma família finita de progressões cujos módulos têm multiplicidade
no máximo τ₄. -/
theorem aplica_BV (hBV : BVMoebius) {A₂ : ℝ} (hA₂ : 0 < A₂) :
    ∃ B K : ℝ, 0 < B ∧ 0 ≤ K ∧ ∀ {ι : Type} (I : Finset ι) (M c t : ι → ℕ) (Y Q : ℝ), 2 ≤ Y →
      Q ≤ Real.sqrt Y / (Real.log Y) ^ B → (∀ i ∈ I, 1 ≤ M i ∧ (M i : ℝ) ≤ Q) →
      (∀ i ∈ I, (t i : ℝ) ≤ Y) →
      (∀ m, ((I.filter (fun i => M i = m)).card : ℝ) ≤ tau4 m) →
      ∑ i ∈ I, |∑ n ∈ (Finset.Icc 1 (t i)).filter (fun n => n % M i = c i % M i), ((μ n : ℤ) : ℝ)|
        ≤ K * Y / (Real.log Y) ^ A₂ := by
  obtain ⟨B, K, hB, hK, hbv⟩ := hBV A₂ hA₂
  refine ⟨B, K, hB, hK, fun {ι} I M c t Y Q hY hQ hM ht hmult => ?_⟩
  classical
  set F : ι → ℝ := fun i =>
    |∑ n ∈ (Finset.Icc 1 (t i)).filter (fun n => n % M i = c i % M i), ((μ n : ℤ) : ℝ)| with hF
  -- escolha, para cada módulo, um índice de valor máximo
  have hsel : ∀ m, ∃ a b : ℕ, (b : ℝ) ≤ Y ∧ ∀ i ∈ I.filter (fun i => M i = m),
      F i ≤ |∑ n ∈ (Finset.Icc 1 b).filter (fun n => n % m = a % m), ((μ n : ℤ) : ℝ)| := by
    intro m
    rcases (I.filter (fun i => M i = m)).eq_empty_or_nonempty with hE | hne
    · refine ⟨0, 0, ?_, ?_⟩
      · have := (Real.sqrt_nonneg Y); simp; linarith
      · intro i hi; rw [hE] at hi; exact absurd hi (Finset.notMem_empty i)
    · obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_max_image _ F hne
      have hMi₀ : M i₀ = m := (Finset.mem_filter.mp hi₀).2
      refine ⟨c i₀, t i₀, ht i₀ (Finset.mem_filter.mp hi₀).1, fun i hi => ?_⟩
      have := hmax i hi
      simp only [hF] at this ⊢
      rw [hMi₀] at this
      exact this
  choose a b hbY hab using hsel
  have hQ0 : ∀ i ∈ I, M i ∈ Finset.Icc 1 ⌊Q⌋₊ := by
    intro i hi
    exact Finset.mem_Icc.mpr ⟨(hM i hi).1, Nat.le_floor (hM i hi).2⟩
  calc ∑ i ∈ I, F i
      = ∑ m ∈ Finset.Icc 1 ⌊Q⌋₊, ∑ i ∈ I.filter (fun i => M i = m), F i :=
        (Finset.sum_fiberwise_of_maps_to hQ0 F).symm
    _ ≤ ∑ m ∈ Finset.Icc 1 ⌊Q⌋₊, (tau4 m : ℝ) *
          |∑ n ∈ (Finset.Icc 1 (b m)).filter (fun n => n % m = a m % m), ((μ n : ℤ) : ℝ)| := by
        refine Finset.sum_le_sum fun m _ => ?_
        calc ∑ i ∈ I.filter (fun i => M i = m), F i
            ≤ ∑ i ∈ I.filter (fun i => M i = m),
                |∑ n ∈ (Finset.Icc 1 (b m)).filter (fun n => n % m = a m % m), ((μ n : ℤ) : ℝ)| :=
              Finset.sum_le_sum (hab m)
          _ = ((I.filter (fun i => M i = m)).card : ℝ) *
                |∑ n ∈ (Finset.Icc 1 (b m)).filter (fun n => n % m = a m % m), ((μ n : ℤ) : ℝ)| := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ _ := mul_le_mul_of_nonneg_right (hmult m) (abs_nonneg _)
    _ ≤ K * Y / (Real.log Y) ^ A₂ := hbv Y hY Q hQ a b hbY

/-! ## 2. Uma progressão -/

theorem coprimo_de_sol {k Q m₀ : ℕ} (hQ : Q % 2 = 1) (h : k * m₀ ≡ 2 [MOD Q]) {g : ℕ}
    (hgQ : g ∣ Q) (hg : g ∣ k * m₀) : g = 1 := by
  have h1 : k * m₀ ≡ 2 [MOD g] := h.of_dvd hgQ
  have h2 : k * m₀ ≡ 0 [MOD g] := (Nat.modEq_zero_iff_dvd.mpr hg)
  have h3 : 2 ≡ 0 [MOD g] := h1.symm.trans h2
  have h4 : g ∣ 2 := Nat.modEq_zero_iff_dvd.mp h3
  have hgodd : Odd g := Odd.of_dvd_nat (Nat.odd_iff.mpr hQ) hgQ
  rcases (Nat.dvd_prime Nat.prime_two).mp h4 with h6 | h6
  · exact h6
  · rw [h6] at hgodd; exact absurd hgodd (by decide)

/-- As soluções de `k·m ≡ 2 (mod Q)`, `m` ímpar, `D | m` formam uma classe módulo `2QD`. -/
theorem classe_unica {k Q D m₀ : ℕ} (hQ : Q % 2 = 1) (hD : D % 2 = 1)
    (h₀ : k * m₀ ≡ 2 [MOD Q] ∧ m₀ % 2 = 1 ∧ D ∣ m₀) (m : ℕ) :
    (k * m ≡ 2 [MOD Q] ∧ m % 2 = 1 ∧ D ∣ m) ↔ m ≡ m₀ [MOD 2 * Q * D] := by
  obtain ⟨hk0, hm0, hD0⟩ := h₀
  have hQk : Nat.gcd Q k = 1 :=
    coprimo_de_sol hQ hk0 (Nat.gcd_dvd_left Q k) ((Nat.gcd_dvd_right Q k).trans (dvd_mul_right k m₀))
  have hQD : Nat.Coprime Q D :=
    coprimo_de_sol hQ hk0 (Nat.gcd_dvd_left Q D) ((Nat.gcd_dvd_right Q D).trans
      (hD0.trans (dvd_mul_left m₀ k)))
  have h2Q : Nat.Coprime 2 Q := by
    rw [Nat.coprime_two_left]; exact Nat.odd_iff.mpr hQ
  have h2D : Nat.Coprime 2 D := by
    rw [Nat.coprime_two_left]; exact Nat.odd_iff.mpr hD
  have h2QD : Nat.Coprime (2 * Q) D := Nat.coprime_mul_iff_left.mpr ⟨h2D, hQD⟩
  constructor
  · rintro ⟨hk, hm, hDm⟩
    have e1 : m ≡ m₀ [MOD Q] := Nat.ModEq.cancel_left_of_coprime hQk (hk.trans hk0.symm)
    have e2 : m ≡ m₀ [MOD 2] := by
      unfold Nat.ModEq; rw [hm, hm0]
    have e3 : m ≡ m₀ [MOD D] :=
      (Nat.modEq_zero_iff_dvd.mpr hDm).trans (Nat.modEq_zero_iff_dvd.mpr hD0).symm
    exact (Nat.modEq_and_modEq_iff_modEq_mul h2QD).mp
      ⟨(Nat.modEq_and_modEq_iff_modEq_mul h2Q).mp ⟨e2, e1⟩, e3⟩
  · intro h
    have e1 : m ≡ m₀ [MOD Q] := (h.of_dvd ⟨2 * D, by ring⟩)
    have e2 : m ≡ m₀ [MOD 2] := (h.of_dvd ⟨Q * D, by ring⟩)
    have e3 : m ≡ m₀ [MOD D] := (h.of_dvd ⟨2 * Q, by ring⟩)
    refine ⟨(e1.mul_left k).trans hk0, ?_, ?_⟩
    · unfold Nat.ModEq at e2; rw [e2, hm0]
    · exact (Nat.modEq_zero_iff_dvd.mp ((e3.trans (Nat.modEq_zero_iff_dvd.mpr hD0))))

/-! ## 3. Bonferroni com divisores -/

theorem prod_primos_dvd_iff {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime) (h : ℕ) :
    (∏ p ∈ T, p) ∣ h ↔ ∀ p ∈ T, p ∣ h := by
  constructor
  · intro hd p hp; exact (Finset.dvd_prod_of_mem _ hp).trans hd
  · intro hd; exact Finset.prod_primes_dvd h (fun p hp => (hT p hp).prime) hd

/-- **Bonferroni** para "nenhum primo de `U` divide `h`", com os divisores `∏T`. -/
theorem bonf_dvd (U : Finset ℕ) (hU : ∀ p ∈ U, p.Prime) (h R : ℕ) :
    |(if ∀ p ∈ U, ¬ p ∣ h then (1 : ℝ) else 0)
        - ∑ T ∈ U.powerset with T.card ≤ R, (-1 : ℝ) ^ T.card * (if (∏ p ∈ T, p) ∣ h then 1 else 0)|
      ≤ ∑ T ∈ U.powerset with T.card = R + 1, (if (∏ p ∈ T, p) ∣ h then (1 : ℝ) else 0) := by
  set V := U.filter (· ∣ h) with hV
  have hVU : V ⊆ U := Finset.filter_subset _ _
  have hdvd : ∀ T ∈ U.powerset, ((∏ p ∈ T, p) ∣ h ↔ T ⊆ V) := by
    intro T hT
    have hTU := Finset.mem_powerset.mp hT
    rw [prod_primos_dvd_iff (fun p hp => hU p (hTU hp))]
    constructor
    · intro hd p hp; exact Finset.mem_filter.mpr ⟨hTU hp, hd p hp⟩
    · intro hs p hp; exact (Finset.mem_filter.mp (hs hp)).2
  have e1 : (if ∀ p ∈ U, ¬ p ∣ h then (1 : ℝ) else 0) = if V = ∅ then 1 else 0 := by
    congr 1
    apply propext
    rw [hV, Finset.filter_eq_empty_iff]
  have e2 : ∑ T ∈ U.powerset with T.card ≤ R, (-1 : ℝ) ^ T.card *
        (if (∏ p ∈ T, p) ∣ h then 1 else 0)
      = ∑ T ∈ V.powerset with T.card ≤ R, (-1 : ℝ) ^ T.card := by
    rw [Finset.sum_filter, Finset.sum_filter]
    symm
    rw [← Finset.sum_subset (Finset.powerset_mono.mpr hVU) ?_]
    · refine Finset.sum_congr rfl fun T hT => ?_
      have hT' : T ⊆ V := Finset.mem_powerset.mp hT
      have hd : (∏ p ∈ T, p) ∣ h := (hdvd T (Finset.mem_powerset.mpr (hT'.trans hVU))).mpr hT'
      rw [ite_eq_left hd, mul_one]
    · intro T hT hTn
      have hd : ¬ (∏ p ∈ T, p) ∣ h := fun hd => hTn (Finset.mem_powerset.mpr ((hdvd T hT).mp hd))
      split_ifs <;> simp [hd]
  have e3 : ∑ T ∈ U.powerset with T.card = R + 1, (if (∏ p ∈ T, p) ∣ h then (1 : ℝ) else 0)
      = ((V.powerset.filter (fun T => T.card = R + 1)).card : ℝ) := by
    rw [Finset.sum_filter, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    symm
    rw [← Finset.sum_subset (Finset.powerset_mono.mpr hVU) ?_]
    · refine Finset.sum_congr rfl fun T hT => ?_
      have hT' : T ⊆ V := Finset.mem_powerset.mp hT
      have hd : (∏ p ∈ T, p) ∣ h := (hdvd T (Finset.mem_powerset.mpr (hT'.trans hVU))).mpr hT'
      split_ifs <;> simp
    · intro T hT hTn
      have hd : ¬ (∏ p ∈ T, p) ∣ h := fun hd => hTn (Finset.mem_powerset.mpr ((hdvd T hT).mp hd))
      split_ifs <;> simp [hd]
  rw [e1, e2, e3]
  exact bonferroni V R

/-! ## 4. Funções simétricas elementares -/

theorem bernoulli_bin (s a : ℝ) (hs : 0 ≤ s) (ha : 0 ≤ a) (n : ℕ) :
    s ^ (n + 1) + (n + 1) * a * s ^ n ≤ (s + a) ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : 0 ≤ s ^ n := pow_nonneg hs n
    calc s ^ (n + 1 + 1) + ((n + 1 : ℕ) + 1 : ℝ) * a * s ^ (n + 1)
        ≤ (s ^ (n + 1) + (n + 1) * a * s ^ n) * (s + a) := by
          push_cast
          have h2 : 0 ≤ (n + 1) * a * a * s ^ n := by positivity
          have e : (s ^ (n + 1) + (n + 1) * a * s ^ n) * (s + a)
              = s ^ (n + 1 + 1) + ((n : ℝ) + 1 + 1) * a * s ^ (n + 1) + (n + 1) * a * a * s ^ n := by
            ring
          rw [e]; linarith
      _ ≤ (s + a) ^ (n + 1) * (s + a) := mul_le_mul_of_nonneg_right ih (by linarith)
      _ = (s + a) ^ (n + 1 + 1) := (pow_succ _ _).symm

/-- `Σ_{T ⊆ P, |T| = r} ∏_{p∈T} x_p ≤ (Σ_{p∈P} x_p)^r / r!` para `x ≥ 0`. -/
theorem esymm_le (x : ℕ → ℝ) (hx : ∀ p, 0 ≤ x p) (P : Finset ℕ) (r : ℕ) :
    ∑ T ∈ P.powersetCard r, ∏ p ∈ T, x p ≤ (∑ p ∈ P, x p) ^ r / r.factorial := by
  induction P using Finset.induction_on generalizing r with
  | empty =>
    cases r with
    | zero => simp
    | succ r =>
      have : Finset.powersetCard (r + 1) (∅ : Finset ℕ) = ∅ :=
        Finset.powersetCard_eq_empty.mpr (by simp)
      rw [this]; simp
  | insert a P haP ih =>
    cases r with
    | zero => simp
    | succ n =>
      rw [Finset.powersetCard_succ_insert haP, Finset.sum_union, Finset.sum_image,
        Finset.sum_insert haP]
      · have e : ∀ T ∈ P.powersetCard n, ∏ p ∈ insert a T, x p = x a * ∏ p ∈ T, x p := by
          intro T hT
          have : a ∉ T := fun h => haP ((Finset.mem_powersetCard.mp hT).1 h)
          rw [Finset.prod_insert this]
        rw [Finset.sum_congr rfl e, ← Finset.mul_sum]
        have h1 := ih (n + 1)
        have h2 := ih n
        set s := ∑ p ∈ P, x p
        have hs : 0 ≤ s := Finset.sum_nonneg fun p _ => hx p
        have ha := hx a
        have hb := bernoulli_bin s (x a) hs ha n
        have hfac : ((n + 1).factorial : ℝ) = (n + 1) * n.factorial := by
          push_cast [Nat.factorial_succ]; ring
        have hf0 : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
        calc ∑ T ∈ P.powersetCard (n + 1), ∏ p ∈ T, x p + x a * ∑ T ∈ P.powersetCard n, ∏ p ∈ T, x p
            ≤ s ^ (n + 1) / (n + 1).factorial + x a * (s ^ n / n.factorial) :=
              add_le_add h1 (mul_le_mul_of_nonneg_left h2 ha)
          _ = (s ^ (n + 1) + (n + 1) * x a * s ^ n) / (n + 1).factorial := by
              rw [hfac]; field_simp
          _ ≤ (x a + s) ^ (n + 1) / (n + 1).factorial := by
              apply div_le_div_of_nonneg_right _ (by positivity)
              rw [add_comm (x a) s]; exact hb
      · intro T₁ h₁ T₂ h₂ heq
        have h₁' : a ∉ T₁ := fun h => haP ((Finset.mem_powersetCard.mp h₁).1 h)
        have h₂' : a ∉ T₂ := fun h => haP ((Finset.mem_powersetCard.mp h₂).1 h)
        have := congrArg (fun S => S.erase a) heq
        simpa [Finset.erase_insert h₁', Finset.erase_insert h₂'] using this
      · rw [Finset.disjoint_left]
        intro T h₁ h₂
        obtain ⟨T', hT', rfl⟩ := Finset.mem_image.mp h₂
        exact haP ((Finset.mem_powersetCard.mp h₁).1 (Finset.mem_insert_self a T'))

/-! ## 5. Aspereza e crivo como indicadoras -/

/-- Os primos `≤ z`. -/
noncomputable def Pz (z : ℝ) : Finset ℕ := (Finset.Icc 1 ⌊z⌋₊).filter Nat.Prime

theorem Rz_eq (z : ℝ) (hz : 0 ≤ z) {h : ℕ} (hh : h ≠ 0) :
    Rz z h = if ∀ p ∈ Pz z, ¬ p ∣ h then (1 : ℝ) else 0 := by
  rw [Rz_apply]
  congr 1
  apply propext
  unfold aspero Pz
  constructor
  · rintro ⟨_, h1⟩ p hp hd
    have hp' := Finset.mem_filter.mp hp
    have hpz : (p : ℝ) ≤ z := by
      have := (Finset.mem_Icc.mp hp'.1).2
      exact (Nat.le_floor_iff hz).mp this
    have := h1 p (Nat.mem_primeFactors.mpr ⟨hp'.2, hd, hh⟩)
    linarith
  · intro h1
    refine ⟨hh, fun p hp => ?_⟩
    have hp' := Nat.mem_primeFactors.mp hp
    by_contra hc
    push Not at hc
    exact h1 p (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp'.1.one_lt.le,
      Nat.le_floor hc⟩, hp'.1⟩) hp'.2.1

theorem um_menos_uu {α x : ℝ} (j N : ℕ) :
    1 - uu α x j N = if ∀ p ∈ Pint α x j, ¬ p ∣ N then (1 : ℝ) else 0 := by
  unfold uu om
  by_cases h : ∀ p ∈ Pint α x j, ¬ p ∣ N
  · have : ((Pint α x j).filter (· ∣ N)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; exact h
    rw [ite_eq_left this, ite_eq_left h]; ring
  · have : ((Pint α x j).filter (· ∣ N)).card ≠ 0 := by
      rw [Ne, Finset.card_eq_zero, Finset.filter_eq_empty_iff]; exact h
    rw [ite_eq_right this, ite_eq_right h]; ring

/-- O crivo pelos intervalos de `S`. -/
noncomputable def crivo (α x : ℝ) (S : Finset ℕ) (N : ℕ) : ℝ := ∏ j ∈ S, (1 - uu α x j N)

theorem crivo_eq {α x : ℝ} (S : Finset ℕ) (N : ℕ) :
    crivo α x S N = if ∀ p ∈ S.biUnion (Pint α x), ¬ p ∣ N then (1 : ℝ) else 0 := by
  unfold crivo
  simp_rw [um_menos_uu]
  induction S using Finset.induction_on with
  | empty => simp
  | insert j S hjS ih =>
    rw [Finset.prod_insert hjS, ih, Finset.biUnion_insert]
    by_cases h1 : ∀ p ∈ Pint α x j, ¬ p ∣ N
    · by_cases h2 : ∀ p ∈ S.biUnion (Pint α x), ¬ p ∣ N
      · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left (Finset.forall_mem_union.mpr ⟨h1, h2⟩)]
        ring
      · rw [ite_eq_left h1, ite_eq_right h2,
          ite_eq_right (fun h => h2 (Finset.forall_mem_union.mp h).2)]
        ring
    · rw [ite_eq_right h1, ite_eq_right (fun h => h1 (Finset.forall_mem_union.mp h).1)]
      ring

theorem crivo_nonneg {α x : ℝ} (S : Finset ℕ) (N : ℕ) : 0 ≤ crivo α x S N := by
  rw [crivo_eq]; split_ifs <;> norm_num

theorem crivo_le_one {α x : ℝ} (S : Finset ℕ) (N : ℕ) : crivo α x S N ≤ 1 := by
  rw [crivo_eq]; split_ifs <;> norm_num

end CotaDoVazamento

#print axioms CotaDoVazamento.aplica_BV
#print axioms CotaDoVazamento.classe_unica
#print axioms CotaDoVazamento.bonf_dvd
#print axioms CotaDoVazamento.esymm_le
#print axioms CotaDoVazamento.crivo_eq
