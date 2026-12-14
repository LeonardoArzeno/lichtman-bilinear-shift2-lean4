/-
# A soma diádica em D da ponte (9.12) de Lichtman   (13/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 13/12/2026: "faça a etapa 1.3 em lean" e "continue a etapa 1.3". Este arquivo: a soma
  Σ_D ⟨f_D, T_D f_D⟩/D de (9.12) (Lichtman, arXiv 2611.28392), com D = 2^e, como soma de
  configurações sem a escala: cada d cai em exatamente um [2^e, 2^{e+1}), e no suporte as
  condições de caixa de (9.7) valem sozinhas.

DEFINIÇÕES (O : DadosOp; Conf, confs, disp, vA, vB, termoC em H13Ponte)
  somaDiadica E = Σ_{e<E} (V²·V^{−(nA+1)}/2^e)·Pair(2^e)   (o lado esquerdo de (9.12) vezes V²;
                  V^{−(nA+1)} é o peso κ_J de (9.9) na versão ordenada).
  termoD c      = [disp c, vA c e vB c primitivos]·(1/(V^{nA}·d))·pp·H^min,  d = prodTup dt.
  HipCaixa O    : Y, M, N > 0, V ≠ 0, η com suporte em [1, 4], M < m ≤ 2M e N < n ≤ 2N na caixa.

O QUE ESTÁ PROVADO
  * `condEst_auto` : se a ∈ [Y, 4Y], 2^e ≤ d < 2^{e+1}, m ∈ (u₁, v₁], y ∈ (u₂, v₂] e
        mdc(a·d·m, y) = 1, então (a·d·m, y) está na caixa B de escala 2^e.
  * `soma_e_termoC` : para c ∈ confs com d < 2^E, Σ_{e<E} (V²V^{−(nA+1)}/2^e)·termoC(2^e) c = termoD c.
  * `somaDiadica_eq` : se todo d = prodTup dt (dt ∈ Tup nA) é < 2^E, então
        somaDiadica E = Σ_{c ∈ confs} termoD c.

HIPÓTESES (não provadas aqui)
  * `HipCaixa O` e d < 2^E: condições de tamanho.

DE ONDE VÊM AS HIPÓTESES
  * são as condições de Lichtman (6.1)–(6.2), (6.9) e (9.5)–(9.7).
-/
import H13Ponte
import Mathlib.Tactic

open Finset

namespace H1Lichtman

open CotaDoVazamento

namespace DadosOp

variable (O : DadosOp)

/-- O lado esquerdo de (9.12), vezes `V²`. -/
noncomputable def somaDiadica (E : ℕ) : ℂ :=
  ∑ e ∈ Finset.range E, ((O.V ^ 2 / O.V ^ (O.nA + 1) / 2 ^ e : ℝ) : ℂ) * O.Pair (2 ^ e)

open Classical in
/-- O termo de uma configuração depois da soma diádica. -/
noncomputable def termoD (c : O.Conf) : ℂ :=
  if O.disp c ∧ Nat.Coprime (O.vA c).1 (O.vA c).2 ∧ Nat.Coprime (O.vB c).1 (O.vB c).2 then
    ((1 / (O.V ^ O.nA * prodTup c.1) : ℝ) : ℂ) * O.pp c.2.2.1 c.2.1 c.2.2.2.1 c.2.2.2.2 *
      O.hmin c.2.2.1 c.2.1 c.2.2.2.1 c.2.2.2.2
  else 0

/-- Hipóteses de tamanho da caixa. -/
structure HipCaixa : Prop where
  hY : 0 < O.Y
  hM : 0 < O.M
  hN : 0 < O.N
  hV : O.V ≠ 0
  hηs : ∀ t, O.η t ≠ 0 → 1 ≤ t ∧ t ≤ 4
  hm : ∀ m ∈ Finset.Ioc O.u₁ O.v₁, O.M < m ∧ (m : ℝ) ≤ 2 * O.M
  hn : ∀ n ∈ Finset.Ioc O.u₂ O.v₂, O.N < n ∧ (n : ℝ) ≤ 2 * O.N

variable {O}

/-- **A caixa de (9.7) contém os vetores do suporte.** -/
theorem condEst_auto (H : O.HipCaixa) {a d m y e : ℕ} (ha1 : O.Y ≤ a) (ha2 : (a : ℝ) ≤ 4 * O.Y)
    (hd1 : 2 ^ e ≤ d) (hd2 : d < 2 ^ (e + 1)) (hm : m ∈ Finset.Ioc O.u₁ O.v₁)
    (hy : y ∈ Finset.Ioc O.u₂ O.v₂) (hcop : Nat.Coprime (a * d * m) y) :
    O.condEst (2 ^ e) (a * d * m, y) := by
  obtain ⟨hm1, hm2⟩ := H.hm m hm
  obtain ⟨hy1, hy2⟩ := H.hn y hy
  have hY := H.hY
  have hM := H.hM
  have hd1' : (2 : ℝ) ^ e ≤ d := by exact_mod_cast hd1
  have hd2' : (d : ℝ) ≤ 2 * 2 ^ e := by
    have : d ≤ 2 ^ (e + 1) := hd2.le
    have h' : (d : ℝ) ≤ (2 : ℝ) ^ (e + 1) := by exact_mod_cast this
    rw [pow_succ] at h'; linarith
  have h2e : (0 : ℝ) < 2 ^ e := by positivity
  refine ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, Finset.mem_Icc.mpr ⟨?_, ?_⟩, hcop⟩
  · apply Nat.ceil_le.mpr
    push_cast
    have h1 : (2 : ℝ) ^ e * O.Y ≤ a * d := by nlinarith
    have h2 : (2 : ℝ) ^ e * O.Y * O.M ≤ a * d * m := by
      have hm0 : (0 : ℝ) ≤ m := by linarith
      nlinarith [mul_le_mul h1 hm1.le hM.le (by positivity : (0 : ℝ) ≤ a * d)]
    linarith
  · apply Nat.le_floor
    push_cast
    have ha0 : (0 : ℝ) ≤ a := by linarith
    have hd0 : (0 : ℝ) ≤ d := by linarith
    have h1 : (a : ℝ) * d ≤ 4 * O.Y * (2 * 2 ^ e) := mul_le_mul ha2 hd2' hd0 (by linarith)
    have h2 : (a : ℝ) * d * m ≤ 4 * O.Y * (2 * 2 ^ e) * (2 * O.M) :=
      mul_le_mul h1 hm2 (by linarith) (by positivity)
    nlinarith
  · exact Nat.ceil_le.mpr hy1.le
  · exact Nat.le_floor hy2

theorem peso_ne_zero_Y (H : O.HipCaixa) {f : O.J → ℕ} {P : ℕ × ℕ} (h : O.peso f P ≠ 0) :
    O.Y ≤ (aProd f : ℝ) ∧ (aProd f : ℝ) ≤ 4 * O.Y :=
  peso_ne_zero_suporte O.toDados H.hY H.hηs h

theorem pp_ne_zero {f g : O.J → ℕ} {P P' : ℕ × ℕ} (h : O.pp f g P P' ≠ 0) :
    O.peso f P ≠ 0 ∧ O.peso g P' ≠ 0 := by
  unfold Dados.pp at h
  constructor
  · intro h0; apply h; rw [h0]; simp
  · intro h0; apply h; rw [h0]; simp

/-- **A soma em `e` de uma configuração.** -/
theorem soma_e_termoC (H : O.HipCaixa) {E : ℕ} {c : O.Conf} (hc : c ∈ O.confs)
    (hE : prodTup c.1 < 2 ^ E) :
    ∑ e ∈ Finset.range E, ((O.V ^ 2 / O.V ^ (O.nA + 1) / 2 ^ e : ℝ) : ℂ) * O.termoC (2 ^ e) c
      = O.termoD c := by
  obtain ⟨hdt, hg, hf, hP, hP'⟩ := mem_confs.mp hc
  set d := prodTup c.1 with hd
  have hd0 : 0 < d := prodTup_pos hdt
  set e₀ := Nat.log 2 d with he₀
  have he1 : 2 ^ e₀ ≤ d := Nat.pow_log_le_self 2 hd0.ne'
  have he2 : d < 2 ^ (e₀ + 1) := Nat.lt_pow_succ_log_self (by norm_num) d
  have he₀E : e₀ < E := by
    by_contra h
    push Not at h
    have : 2 ^ E ≤ 2 ^ e₀ := Nat.pow_le_pow_right (by norm_num) h
    omega
  -- só a escala e₀ contribui
  have hunica : ∀ e : ℕ, (2 : ℝ) ^ e ≤ (d : ℝ) → (d : ℝ) < 2 * 2 ^ e → e = e₀ := by
    intro e h1 h2
    have h1' : 2 ^ e ≤ d := by exact_mod_cast h1
    have h2' : d < 2 ^ (e + 1) := by
      have : (d : ℝ) < (2 : ℝ) ^ (e + 1) := by rw [pow_succ]; linarith
      exact_mod_cast this
    rw [he₀]
    exact (Nat.log_eq_of_pow_le_of_lt_pow h1' h2').symm
  rw [Finset.sum_eq_single e₀]
  · -- a escala e₀
    have hd1 : (2 : ℝ) ^ e₀ ≤ d := by exact_mod_cast he1
    have hd2 : (d : ℝ) < 2 * 2 ^ e₀ := by
      have : (d : ℝ) < (2 : ℝ) ^ (e₀ + 1) := by exact_mod_cast he2
      rw [pow_succ] at this; linarith
    unfold termoC termoD
    by_cases hpp : O.pp c.2.2.1 c.2.1 c.2.2.2.1 c.2.2.2.2 = 0
    · rw [hpp]; split_ifs <;> simp
    obtain ⟨hpf, hpg⟩ := pp_ne_zero hpp
    obtain ⟨haf1, haf2⟩ := peso_ne_zero_Y H hpf
    obtain ⟨hag1, hag2⟩ := peso_ne_zero_Y H hpg
    by_cases hcond : O.disp c ∧ Nat.Coprime (O.vA c).1 (O.vA c).2 ∧
        Nat.Coprime (O.vB c).1 (O.vB c).2
    · have hC : O.condC (2 ^ e₀) c := by
        refine ⟨hcond.1, hd1, hd2, ?_, ?_⟩
        · exact condEst_auto H hag1 hag2 he1 he2 (mem_caixa.mp hP).1 (mem_caixa.mp hP').2
            hcond.2.1
        · exact condEst_auto H haf1 haf2 he1 he2 (mem_caixa.mp hP').1 (mem_caixa.mp hP).2
            hcond.2.2
      rw [if_pos hC, if_pos hcond]
      have hV := H.hV
      have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd0.ne'
      have h2 : (2 : ℝ) ^ e₀ ≠ 0 := by positivity
      have e1 : (O.V ^ 2 / O.V ^ (O.nA + 1) / 2 ^ e₀) * ((2 : ℝ) ^ e₀ / d / O.V)
          = 1 / (O.V ^ O.nA * d) := by
        field_simp
        ring
      rw [← mul_assoc, ← mul_assoc, ← Complex.ofReal_mul, e1]
    · have hC : ¬ O.condC (2 ^ e₀) c := by
        intro hC
        apply hcond
        exact ⟨hC.1, hC.2.2.2.1.2.2, hC.2.2.2.2.2.2⟩
      rw [if_neg hC, if_neg hcond, mul_zero]
  · intro e _ hne
    unfold termoC
    rw [if_neg, mul_zero]
    intro hC
    exact hne (hunica e hC.2.1 hC.2.2.1)
  · intro h
    exact absurd (Finset.mem_range.mpr he₀E) h

/-- **A soma diádica de (9.12) como soma de configurações.** -/
theorem somaDiadica_eq (H : O.HipCaixa) {E : ℕ} (hE : ∀ dt ∈ O.Tup O.nA, prodTup dt < 2 ^ E) :
    O.somaDiadica E = ∑ c ∈ O.confs, O.termoD c := by
  unfold somaDiadica
  simp_rw [Pair_eq, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c hc => ?_
  exact soma_e_termoC H hc (hE _ (mem_confs.mp hc).1)

end DadosOp

end H1Lichtman

#print axioms H1Lichtman.DadosOp.condEst_auto
#print axioms H1Lichtman.DadosOp.soma_e_termoC
#print axioms H1Lichtman.DadosOp.somaDiadica_eq
