/-
# O núcleo bilinear de Lichtman e o tipo II do vazamento numa caixa   (12/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 12/12/2026: "confira a parte com Λ e feche a cota do vazamento, em lean".
  Aqui: o passo (6.8)–(6.10) de Lichtman (arXiv 2611.28392) com o vazamento no lugar de μ.

DEFINIÇÕES
  nB α β x = ⌊(β − α)·ln ln x / ln 2⌋ (o número B de intervalos, Lichtman (4.1)).
  zz ζ x   = exp((ln x)^ζ)              (o corte de aspereza z, Lichtman (3.2)).
  SY α ζ x η J (u₁,v₁,u₂,v₂) b Y q
           = Σ_{f ∈ Afam J} Σ_{m ∈ (u₁,v₁]} Σ_{n ∈ (u₂,v₂]} [m·n + 2 = aProd f · q] η(aProd f/Y)·μ(m)R_z(m)·b(n)
             (a soma S_Y(q) de Lichtman (6.8)–(6.11), com deslocamento 2).
  ParticaoUnidade η : η ≥ 0, η(t) ≠ 0 ⇒ 1 ≤ t ≤ 4, e Σ_{j ∈ ℤ} η(a/2^j) = 1 para a > 0.
  BilinearLichtman α β ζ : existe η com ParticaoUnidade η tal que, para todos A, δ, C > 0, existe
        k ≥ 1 e constantes K, x₀ com: para x ≥ x₀, todo conjunto J de k índices em [1, B(x)] com
        saltos ≥ 3, todos M, N ≥ x^δ com x/4 ≤ M·N ≤ 3x, todos os subintervalos (u₁,v₁] ⊆ (M, 2M],
        (u₂,v₂] ⊆ (N, 2N], todo b com |b| ≤ (ln x)^C e todo j ∈ ℤ:
           Σ_{q} SY(…, 2^j, q)² ≤ K·M·N·2^j·(ln x)^{−A}.

O QUE ESTÁ PROVADO (sem hipótese além das escritas no enunciado)
  * `troca_ramare` : Σ_{m,n} T(m,n)·somaRamare(mn + 2) = Σ_q c(q)·Σ_{f,m,n : mn+2 = aProd f·q} T(m,n).
  * `caixa_bilinear` : numa caixa (u₁,v₁] × (u₂,v₂], se a cota de BilinearLichtman vale para essa caixa
        e todo j, então
        |Σ_{m,n} μ(m)R_z(m)·b(n)·somaRamare(mn + 2)| ≤ #J₀ · √(5·H²·(1 + ln ⌊Y⌋)³·K·(MN)²·(ln x)^{−A}),
        onde J₀ = [−2, jmax] cobre as escalas 2^j dos produtos ativos.

HIPÓTESES (não provadas aqui)
  * `BilinearLichtman α β ζ` é a hipótese deste arquivo e dos seguintes.

DE ONDE VÊM AS HIPÓTESES
  * BilinearLichtman: é a cota de Q_Y = V^{−2}·S_Y (Lichtman, (6.11), Lema 6.2 e Proposições 8.2 e 9.1,
    com V ≤ 1), provada lá para o deslocamento 1 (mn + 1) e coeficientes α_m = μ(m)R_z(m)m^{iv}w(m);
    aqui usada com v = 0, w = 1 e deslocamento 2. A transferência do deslocamento 1 para 2 das
    seções 6, 8 e 11 de Lichtman está escrita no Paper 11 do autor (Zenodo 10.5281/zenodo.24781316,
    seção 3). Lichtman 2611.28392 é preprint sem revisão.
-/
import VazamentoRamare
import Contagens
import Mathlib.Tactic

open Filter MostradoresEHLonga

namespace CotaDoVazamento

local notation "μ" => ArithmeticFunction.moebius

/-- `B(x) = ⌊(β − α)·ln ln x / ln 2⌋`. -/
noncomputable def nB (α β x : ℝ) : ℕ := ⌊(β - α) * Real.log (Real.log x) / Real.log 2⌋₊

/-- `z = exp((ln x)^ζ)`. -/
noncomputable def zz (ζ x : ℝ) : ℝ := Real.exp ((Real.log x) ^ ζ)

/-- A soma `S_Y(q)` de Lichtman (6.8), deslocamento 2. -/
noncomputable def SY (α ζ x : ℝ) (η : ℝ → ℝ) (J : Finset ℕ) (u₁ v₁ u₂ v₂ : ℕ) (b : ℕ → ℝ)
    (Y : ℝ) (q : ℕ) : ℝ :=
  ∑ f ∈ Afam α x J, ∑ m ∈ Finset.Ioc u₁ v₁, ∑ n ∈ Finset.Ioc u₂ v₂,
    if m * n + 2 = aProd f * q then η ((aProd f : ℝ) / Y) * nuZ (zz ζ x) m * b n else 0

/-- Partição diádica da unidade (Lichtman, seção 6). -/
def ParticaoUnidade (η : ℝ → ℝ) : Prop :=
  (∀ t, 0 ≤ η t) ∧ (∀ t, η t ≠ 0 → 1 ≤ t ∧ t ≤ 4) ∧
    ∀ a : ℝ, 0 < a → ∀ s : Finset ℤ, (∀ j : ℤ, j ∉ s → η (a / 2 ^ j) = 0) →
      ∑ j ∈ s, η (a / 2 ^ j) = 1

/-- **A hipótese bilinear** (Lichtman, Lema 6.2 + Proposições 8.2 e 9.1, deslocamento 2). -/
def BilinearLichtman (α β ζ : ℝ) : Prop :=
  ∃ η : ℝ → ℝ, ParticaoUnidade η ∧
    ∀ A δ C : ℝ, 0 < A → 0 < δ → 0 < C →
    ∃ k : ℕ, 1 ≤ k ∧ ∃ K x₀ : ℝ, 0 ≤ K ∧ ∀ x : ℝ, x₀ ≤ x →
      ∀ J : Finset ℕ, J.card = k → J ⊆ Finset.Icc 1 (nB α β x) →
        (∀ i ∈ J, ∀ j ∈ J, i < j → i + 3 ≤ j) →
      ∀ M N : ℝ, x ^ δ ≤ M → x ^ δ ≤ N → x / 4 ≤ M * N → M * N ≤ 3 * x →
      ∀ u₁ v₁ u₂ v₂ : ℕ, (∀ m ∈ Finset.Ioc u₁ v₁, M < m ∧ (m : ℝ) ≤ 2 * M) →
        (∀ n ∈ Finset.Ioc u₂ v₂, N < n ∧ (n : ℝ) ≤ 2 * N) →
      ∀ b : ℕ → ℝ, (∀ n, |b n| ≤ (Real.log x) ^ C) →
      ∀ j : ℤ,
        ∑ q ∈ Finset.Icc 1 (⌊4 * M * N⌋₊ + 2), (SY α ζ x η J u₁ v₁ u₂ v₂ b (2 ^ j) q) ^ 2
          ≤ K * (M * N) * 2 ^ j * (Real.log x) ^ (-A)

theorem abs_nuZ_le (z : ℝ) (m : ℕ) : |nuZ z m| ≤ 1 := by
  rw [nuZ_apply, abs_mul]
  have h1 : |((μ m : ℤ) : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  have h2 : |Rz z m| ≤ 1 := by rw [abs_of_nonneg (Rz_nonneg z m)]; exact Rz_le_one z m
  calc |((μ m : ℤ) : ℝ)| * |Rz z m| ≤ 1 * 1 := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
    _ = 1 := one_mul 1

/-! ## 1. A troca de somas (Lichtman (6.8)–(6.9)) -/

theorem dvd_ite_soma {a v Q : ℕ} (ha : 1 ≤ a) (hv : 1 ≤ v) (hvQ : v ≤ Q) (c : ℕ → ℝ) :
    (if a ∣ v then c (v / a) else 0)
      = ∑ q ∈ Finset.Icc 1 Q, (if v = a * q then c q else 0) := by
  by_cases hd : a ∣ v
  · rw [ite_eq_left hd]
    have hq1 : 1 ≤ v / a := Nat.div_pos (Nat.le_of_dvd (by omega) hd) (by omega)
    have hqQ : v / a ≤ Q := (Nat.div_le_self v a).trans hvQ
    rw [Finset.sum_eq_single_of_mem (v / a) (Finset.mem_Icc.mpr ⟨hq1, hqQ⟩)]
    · rw [ite_eq_left (Nat.mul_div_cancel' hd).symm]
    · intro q _ hq
      split_ifs with h
      · exact absurd (by rw [h, Nat.mul_div_cancel_left q (by omega)]) hq
      · rfl
  · rw [ite_eq_right hd]
    symm
    refine Finset.sum_eq_zero fun q _ => ?_
    split_ifs with h
    · exact absurd ⟨q, h⟩ hd
    · rfl

/-- **Troca de somas**: `Σ_{m,n} T·somaRamare(mn+2) = Σ_q c(q)·S(q)`. -/
theorem troca_ramare (α x : ℝ) (h : ℕ → ℝ) (J : Finset ℕ) (phiM : ℕ → ℝ)
    (I₁ I₂ : Finset ℕ) (T : ℕ → ℕ → ℝ) (Q : ℕ) (hQ : ∀ m ∈ I₁, ∀ n ∈ I₂, m * n + 2 ≤ Q)
    (ha : ∀ f ∈ Afam α x J, 1 ≤ aProd f) :
    ∑ m ∈ I₁, ∑ n ∈ I₂, T m n * somaRamare α x h J phiM (m * n + 2)
      = ∑ q ∈ Finset.Icc 1 Q, cR α x h J phiM q *
          ∑ f ∈ Afam α x J, ∑ m ∈ I₁, ∑ n ∈ I₂,
            (if m * n + 2 = aProd f * q then T m n else 0) := by
  have e1 : ∀ m ∈ I₁, ∀ n ∈ I₂, T m n * somaRamare α x h J phiM (m * n + 2)
      = ∑ f ∈ Afam α x J, ∑ q ∈ Finset.Icc 1 Q,
          (if m * n + 2 = aProd f * q then T m n * cR α x h J phiM q else 0) := by
    intro m hm n hn
    unfold somaRamare
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun f hf => ?_
    rw [dvd_ite_soma (ha f hf) (by omega) (hQ m hm n hn), Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    split_ifs <;> ring
  calc ∑ m ∈ I₁, ∑ n ∈ I₂, T m n * somaRamare α x h J phiM (m * n + 2)
      = ∑ m ∈ I₁, ∑ n ∈ I₂, ∑ f ∈ Afam α x J, ∑ q ∈ Finset.Icc 1 Q,
          (if m * n + 2 = aProd f * q then T m n * cR α x h J phiM q else 0) :=
        Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun n hn => e1 m hm n hn
    _ = ∑ m ∈ I₁, ∑ n ∈ I₂, ∑ q ∈ Finset.Icc 1 Q, ∑ f ∈ Afam α x J,
          (if m * n + 2 = aProd f * q then T m n * cR α x h J phiM q else 0) :=
        Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => Finset.sum_comm
    _ = ∑ m ∈ I₁, ∑ q ∈ Finset.Icc 1 Q, ∑ n ∈ I₂, ∑ f ∈ Afam α x J,
          (if m * n + 2 = aProd f * q then T m n * cR α x h J phiM q else 0) :=
        Finset.sum_congr rfl fun m _ => Finset.sum_comm
    _ = ∑ q ∈ Finset.Icc 1 Q, ∑ m ∈ I₁, ∑ n ∈ I₂, ∑ f ∈ Afam α x J,
          (if m * n + 2 = aProd f * q then T m n * cR α x h J phiM q else 0) :=
        Finset.sum_comm
    _ = ∑ q ∈ Finset.Icc 1 Q, ∑ f ∈ Afam α x J, ∑ m ∈ I₁, ∑ n ∈ I₂,
          (if m * n + 2 = aProd f * q then T m n * cR α x h J phiM q else 0) := by
        refine Finset.sum_congr rfl fun q _ => ?_
        calc ∑ m ∈ I₁, ∑ n ∈ I₂, ∑ f ∈ Afam α x J,
              (if m * n + 2 = aProd f * q then T m n * cR α x h J phiM q else 0)
            = ∑ m ∈ I₁, ∑ f ∈ Afam α x J, ∑ n ∈ I₂,
              (if m * n + 2 = aProd f * q then T m n * cR α x h J phiM q else 0) :=
              Finset.sum_congr rfl fun m _ => Finset.sum_comm
          _ = _ := Finset.sum_comm
    _ = ∑ q ∈ Finset.Icc 1 Q, cR α x h J phiM q *
          ∑ f ∈ Afam α x J, ∑ m ∈ I₁, ∑ n ∈ I₂,
            (if m * n + 2 = aProd f * q then T m n else 0) := by
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun f _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        split_ifs <;> ring

/-! ## 2. A partição da unidade -/

theorem particao_S {α ζ x : ℝ} {η : ℝ → ℝ} (hη : ParticaoUnidade η) {J : Finset ℕ}
    {u₁ v₁ u₂ v₂ : ℕ} (b : ℕ → ℝ) (J₀ : Finset ℤ)
    (hJ₀ : ∀ f ∈ Afam α x J, ∀ j : ℤ, j ∉ J₀ → η ((aProd f : ℝ) / 2 ^ j) = 0)
    (ha : ∀ f ∈ Afam α x J, 1 ≤ aProd f) (q : ℕ) :
    ∑ f ∈ Afam α x J, ∑ m ∈ Finset.Ioc u₁ v₁, ∑ n ∈ Finset.Ioc u₂ v₂,
        (if m * n + 2 = aProd f * q then nuZ (zz ζ x) m * b n else 0)
      = ∑ j ∈ J₀, SY α ζ x η J u₁ v₁ u₂ v₂ b (2 ^ j) q := by
  unfold SY
  have step : ∀ f ∈ Afam α x J, ∑ m ∈ Finset.Ioc u₁ v₁, ∑ n ∈ Finset.Ioc u₂ v₂,
        (if m * n + 2 = aProd f * q then nuZ (zz ζ x) m * b n else 0)
      = ∑ j ∈ J₀, ∑ m ∈ Finset.Ioc u₁ v₁, ∑ n ∈ Finset.Ioc u₂ v₂,
          (if m * n + 2 = aProd f * q then
            η ((aProd f : ℝ) / 2 ^ j) * nuZ (zz ζ x) m * b n else 0) := by
    intro f hf
    have hpart : ∑ j ∈ J₀, η ((aProd f : ℝ) / 2 ^ j) = 1 :=
      hη.2.2 _ (by exact_mod_cast ha f hf) J₀ (hJ₀ f hf)
    calc ∑ m ∈ Finset.Ioc u₁ v₁, ∑ n ∈ Finset.Ioc u₂ v₂,
          (if m * n + 2 = aProd f * q then nuZ (zz ζ x) m * b n else 0)
        = ∑ m ∈ Finset.Ioc u₁ v₁, ∑ n ∈ Finset.Ioc u₂ v₂,
            ∑ j ∈ J₀, (if m * n + 2 = aProd f * q then
              η ((aProd f : ℝ) / 2 ^ j) * nuZ (zz ζ x) m * b n else 0) := by
          refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
          split_ifs
          · rw [← Finset.sum_mul, ← Finset.sum_mul, hpart, one_mul]
          · simp
      _ = ∑ m ∈ Finset.Ioc u₁ v₁, ∑ j ∈ J₀, ∑ n ∈ Finset.Ioc u₂ v₂,
            (if m * n + 2 = aProd f * q then
              η ((aProd f : ℝ) / 2 ^ j) * nuZ (zz ζ x) m * b n else 0) :=
          Finset.sum_congr rfl fun m _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  rw [Finset.sum_congr rfl step]
  exact Finset.sum_comm

/-- `S_Y(q) = 0` para `q > (4MN+2)/2^j`. -/
theorem SY_zero {α ζ x : ℝ} {η : ℝ → ℝ} (hη : ParticaoUnidade η) {J : Finset ℕ}
    {u₁ v₁ u₂ v₂ : ℕ} {P : ℝ} (hP : ∀ m ∈ Finset.Ioc u₁ v₁, ∀ n ∈ Finset.Ioc u₂ v₂,
      ((m * n + 2 : ℕ) : ℝ) ≤ P) (b : ℕ → ℝ) (j : ℤ) {q : ℕ} (hq : P / 2 ^ j < q) :
    SY α ζ x η J u₁ v₁ u₂ v₂ b (2 ^ j) q = 0 := by
  unfold SY
  refine Finset.sum_eq_zero fun f _ => Finset.sum_eq_zero fun m hm =>
    Finset.sum_eq_zero fun n hn => ?_
  split_ifs with he
  · have hpow : (0 : ℝ) < 2 ^ j := zpow_pos (by norm_num) j
    by_cases h0 : η ((aProd f : ℝ) / 2 ^ j) = 0
    · rw [h0]; ring
    · exfalso
      have h1 := (hη.2.1 _ h0).1
      rw [le_div_iff₀ hpow, one_mul] at h1
      have hv : ((m * n + 2 : ℕ) : ℝ) = (aProd f : ℝ) * q := by exact_mod_cast he
      have := hP m hm n hn
      rw [div_lt_iff₀ hpow] at hq
      have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
      nlinarith
  · rfl

/-! ## 3. A caixa -/

/-- **Tipo II do vazamento numa caixa** a partir da cota bilinear. -/
theorem caixa_bilinear {α ζ x : ℝ} (hx : 1 ≤ x) {η : ℝ → ℝ} (hη : ParticaoUnidade η)
    {h : ℕ → ℝ} {Y Hm : ℝ} (hY : ∀ k : ℕ, Y ≤ k → h k = 0) (hH : ∀ k, |h k| ≤ Hm)
    {J : Finset ℕ} {phiM : ℕ → ℝ} (hphi1 : ∀ N, |phiM N| ≤ 1)
    {u₁ v₁ u₂ v₂ : ℕ} {M N : ℝ} (hM : ∀ m ∈ Finset.Ioc u₁ v₁, M < m ∧ (m : ℝ) ≤ 2 * M)
    (hN : ∀ n ∈ Finset.Ioc u₂ v₂, N < n ∧ (n : ℝ) ≤ 2 * N) (hM0 : 0 < M) (hN0 : 0 < N)
    (hMN : 2 ≤ M * N) (b : ℕ → ℝ) (J₀ : Finset ℤ)
    (hJ₀ : ∀ f ∈ Afam α x J, ∀ j : ℤ, j ∉ J₀ → η ((aProd f : ℝ) / 2 ^ j) = 0)
    {K A : ℝ} (hK : 0 ≤ K)
    (hbil : ∀ j : ℤ, ∑ q ∈ Finset.Icc 1 (⌊4 * M * N⌋₊ + 2),
        (SY α ζ x η J u₁ v₁ u₂ v₂ b (2 ^ j) q) ^ 2
          ≤ K * (M * N) * 2 ^ j * (Real.log x) ^ (-A)) :
    |∑ m ∈ Finset.Ioc u₁ v₁, ∑ n ∈ Finset.Ioc u₂ v₂,
        nuZ (zz ζ x) m * b n * somaRamare α x h J phiM (m * n + 2)|
      ≤ (J₀.card : ℝ) * Real.sqrt (5 * Hm ^ 2 * (1 + Real.log ⌊Y⌋₊) ^ 3 * K * (M * N) ^ 2 *
          (Real.log x) ^ (-A)) := by
  set Qm := ⌊4 * M * N⌋₊ + 2 with hQm
  have hHm : 0 ≤ Hm := (abs_nonneg _).trans (hH 0)
  have ha : ∀ f ∈ Afam α x J, 1 ≤ aProd f := by
    intro f hf
    unfold aProd
    exact Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun j _ =>
      (prime_of_mem_Pint (mem_Afam.mp hf j)).ne_zero)
  -- cotas da caixa
  have hbox : ∀ m ∈ Finset.Ioc u₁ v₁, ∀ n ∈ Finset.Ioc u₂ v₂,
      ((m * n + 2 : ℕ) : ℝ) ≤ 4 * M * N + 2 := by
    intro m hm n hn
    have h1 := hM m hm
    have h2 := hN n hn
    push_cast
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  have hQ : ∀ m ∈ Finset.Ioc u₁ v₁, ∀ n ∈ Finset.Ioc u₂ v₂, m * n + 2 ≤ Qm := by
    intro m hm n hn
    have := hbox m hm n hn
    have hmn : ((m * n : ℕ) : ℝ) ≤ 4 * M * N := by push_cast at this ⊢; linarith
    have : m * n ≤ ⌊4 * M * N⌋₊ := Nat.le_floor hmn
    omega
  rw [troca_ramare α x h J phiM _ _ (fun m n => nuZ (zz ζ x) m * b n) Qm hQ ha]
  simp_rw [particao_S hη b J₀ hJ₀ ha]
  -- troca q ↔ j
  have e : ∑ q ∈ Finset.Icc 1 Qm, cR α x h J phiM q *
        ∑ j ∈ J₀, SY α ζ x η J u₁ v₁ u₂ v₂ b (2 ^ j) q
      = ∑ j ∈ J₀, ∑ q ∈ Finset.Icc 1 Qm, cR α x h J phiM q * SY α ζ x η J u₁ v₁ u₂ v₂ b (2 ^ j) q := by
    simp_rw [Finset.mul_sum]; exact Finset.sum_comm
  rw [e]
  set C3 := (1 + Real.log ⌊Y⌋₊) ^ 3 with hC3
  have hC3 : 0 ≤ C3 := by
    have := log_nonneg_nat ⌊Y⌋₊; positivity
  -- cada j
  have hj : ∀ j ∈ J₀, |∑ q ∈ Finset.Icc 1 Qm, cR α x h J phiM q * SY α ζ x η J u₁ v₁ u₂ v₂ b (2 ^ j) q|
      ≤ Real.sqrt (5 * Hm ^ 2 * C3 * K * (M * N) ^ 2 * (Real.log x) ^ (-A)) := by
    intro j _
    have hpow : (0 : ℝ) < 2 ^ j := zpow_pos (by norm_num) j
    set Qj := ⌊(4 * M * N + 2) / 2 ^ j⌋₊ with hQj
    set S := (Finset.Icc 1 Qm).filter (fun q => q ≤ Qj) with hS
    have hrestr : ∑ q ∈ Finset.Icc 1 Qm, cR α x h J phiM q * SY α ζ x η J u₁ v₁ u₂ v₂ b (2 ^ j) q
        = ∑ q ∈ S, cR α x h J phiM q * SY α ζ x η J u₁ v₁ u₂ v₂ b (2 ^ j) q := by
      rw [hS, Finset.sum_filter]
      refine Finset.sum_congr rfl fun q _ => ?_
      split_ifs with hq
      · rfl
      · rw [SY_zero hη hbox b j (P := 4 * M * N + 2), mul_zero]
        push Not at hq
        have : (Qj : ℝ) + 1 ≤ q := by exact_mod_cast hq
        have hfl := Nat.lt_floor_add_one ((4 * M * N + 2) / 2 ^ j)
        rw [← hQj] at hfl
        linarith
    rw [hrestr]
    -- Cauchy–Schwarz
    have hCS := Finset.sum_mul_sq_le_sq_mul_sq S (fun q => cR α x h J phiM q)
      (fun q => SY α ζ x η J u₁ v₁ u₂ v₂ b (2 ^ j) q)
    have hc : ∑ q ∈ S, (cR α x h J phiM q) ^ 2 ≤ Hm ^ 2 * (Qj : ℝ) * C3 := by
      calc ∑ q ∈ S, (cR α x h J phiM q) ^ 2
          ≤ ∑ q ∈ Finset.Icc 1 Qj, (cR α x h J phiM q) ^ 2 := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro q hq
              rw [hS, Finset.mem_filter] at hq
              exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hq.1).1, hq.2⟩
            · intro q _ _; positivity
        _ ≤ ∑ q ∈ Finset.Icc 1 Qj, Hm ^ 2 * ((((q.divisors.filter (· ≤ ⌊Y⌋₊)).card : ℕ) : ℝ)) ^ 2 := by
            refine Finset.sum_le_sum fun q _ => ?_
            have h1 := abs_cR_le h J hphi1 q (α := α) (x := x)
            have h2 := abs_gV_le hY hH q
            have h3 : (((q.divisors.filter (fun k : ℕ => (k : ℝ) < Y)).card : ℕ) : ℝ)
                ≤ (((q.divisors.filter (· ≤ ⌊Y⌋₊)).card : ℕ) : ℝ) := by
              apply Nat.cast_le.mpr
              apply Finset.card_le_card
              intro k hk
              rw [Finset.mem_filter] at hk ⊢
              exact ⟨hk.1, Nat.le_floor hk.2.le⟩
            have h4 : |cR α x h J phiM q| ≤ Hm * (((q.divisors.filter (· ≤ ⌊Y⌋₊)).card : ℕ) : ℝ) :=
              h1.trans (h2.trans (mul_le_mul_of_nonneg_left h3 hHm))
            calc (cR α x h J phiM q) ^ 2 = |cR α x h J phiM q| ^ 2 := (sq_abs _).symm
              _ ≤ (Hm * (((q.divisors.filter (· ≤ ⌊Y⌋₊)).card : ℕ) : ℝ)) ^ 2 :=
                  pow_le_pow_left₀ (abs_nonneg _) h4 2
              _ = _ := by ring
        _ = Hm ^ 2 * ∑ q ∈ Finset.Icc 1 Qj, ((((q.divisors.filter (· ≤ ⌊Y⌋₊)).card : ℕ) : ℝ)) ^ 2 := by
            rw [Finset.mul_sum]
        _ ≤ Hm ^ 2 * ((Qj : ℝ) * C3) :=
            mul_le_mul_of_nonneg_left (soma_tau_quad Qj ⌊Y⌋₊) (by positivity)
        _ = Hm ^ 2 * (Qj : ℝ) * C3 := by ring
    have hs : ∑ q ∈ S, (SY α ζ x η J u₁ v₁ u₂ v₂ b (2 ^ j) q) ^ 2
        ≤ K * (M * N) * 2 ^ j * (Real.log x) ^ (-A) := by
      calc ∑ q ∈ S, (SY α ζ x η J u₁ v₁ u₂ v₂ b (2 ^ j) q) ^ 2
          ≤ ∑ q ∈ Finset.Icc 1 Qm, (SY α ζ x η J u₁ v₁ u₂ v₂ b (2 ^ j) q) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun q _ _ => sq_nonneg _)
        _ ≤ _ := hbil j
    have hQj2 : (Qj : ℝ) * 2 ^ j ≤ 4 * M * N + 2 := by
      have h4 : 0 ≤ (4 * M * N + 2) / 2 ^ j := div_nonneg (by nlinarith) hpow.le
      have := Nat.floor_le h4
      rw [← hQj] at this
      calc (Qj : ℝ) * 2 ^ j ≤ (4 * M * N + 2) / 2 ^ j * 2 ^ j :=
            mul_le_mul_of_nonneg_right this hpow.le
        _ = 4 * M * N + 2 := by field_simp
    have hLA : 0 ≤ (Real.log x) ^ (-A) := Real.rpow_nonneg (Real.log_nonneg hx) _
    have hprod : (∑ q ∈ S, (cR α x h J phiM q) ^ 2) *
        ∑ q ∈ S, (SY α ζ x η J u₁ v₁ u₂ v₂ b (2 ^ j) q) ^ 2
          ≤ 5 * Hm ^ 2 * C3 * K * (M * N) ^ 2 * (Real.log x) ^ (-A) := by
      calc (∑ q ∈ S, (cR α x h J phiM q) ^ 2) *
            ∑ q ∈ S, (SY α ζ x η J u₁ v₁ u₂ v₂ b (2 ^ j) q) ^ 2
          ≤ (Hm ^ 2 * (Qj : ℝ) * C3) * (K * (M * N) * 2 ^ j * (Real.log x) ^ (-A)) :=
            mul_le_mul hc hs (Finset.sum_nonneg fun q _ => sq_nonneg _)
              (mul_nonneg (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) hC3)
        _ = Hm ^ 2 * C3 * K * (M * N) * ((Qj : ℝ) * 2 ^ j) * (Real.log x) ^ (-A) := by ring
        _ ≤ Hm ^ 2 * C3 * K * (M * N) * (4 * M * N + 2) * (Real.log x) ^ (-A) := by
            apply mul_le_mul_of_nonneg_right _ hLA
            exact mul_le_mul_of_nonneg_left hQj2
              (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) hC3) hK) (by nlinarith))
        _ ≤ Hm ^ 2 * C3 * K * (M * N) * (5 * (M * N)) * (Real.log x) ^ (-A) := by
            apply mul_le_mul_of_nonneg_right _ hLA
            apply mul_le_mul_of_nonneg_left _
              (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) hC3) hK) (by nlinarith))
            linarith
        _ = 5 * Hm ^ 2 * C3 * K * (M * N) ^ 2 * (Real.log x) ^ (-A) := by ring
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (hCS.trans hprod)
  calc |∑ j ∈ J₀, ∑ q ∈ Finset.Icc 1 Qm, cR α x h J phiM q * SY α ζ x η J u₁ v₁ u₂ v₂ b (2 ^ j) q|
      ≤ ∑ j ∈ J₀, |∑ q ∈ Finset.Icc 1 Qm, cR α x h J phiM q * SY α ζ x η J u₁ v₁ u₂ v₂ b (2 ^ j) q| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ J₀, Real.sqrt (5 * Hm ^ 2 * C3 * K * (M * N) ^ 2 * (Real.log x) ^ (-A)) :=
        Finset.sum_le_sum hj
    _ = (J₀.card : ℝ) * Real.sqrt (5 * Hm ^ 2 * C3 * K * (M * N) ^ 2 * (Real.log x) ^ (-A)) := by
        rw [Finset.sum_const, nsmul_eq_mul]

end CotaDoVazamento

#print axioms CotaDoVazamento.troca_ramare
#print axioms CotaDoVazamento.particao_S
#print axioms CotaDoVazamento.caixa_bilinear
