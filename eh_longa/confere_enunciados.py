# -*- coding: utf-8 -*-
"""
confere_enunciados.py  (12/12/2026)

Confere numericamente, em N = 10^6, que os objetos definidos nos arquivos Lean desta pasta
são os que o texto descreve. Não prova nada: é um teste de definição.

Objetos (os mesmos nomes dos arquivos Lean):
  rampa Y k      = max(0, ln(k/Y))
  gV h m         = soma em k*d = m de h(k)*mu(d)
  somaG h N      = soma em 1 <= n <= N de Lambda(n) * gV h (n+2)
  FaS w          = soma em d impar <= w de mu(d)/phi(d) * ln(w/d)
  SS             = 2 * prod_{p>2} (1 - 1/(p-1)^2) = 1,3203236...
  corteTenda l k = ln k - (2*rampa(e^(l/2)) k - rampa(e^l) k)

PREVISÕES, escritas antes de rodar:
  P1 (`gemeos_exato`): somaGemeos N = somaG(pesoTenda) N + somaG(corteTenda) N, com erro
     relativo de ponto flutuante < 1e-9.
  P2 (`nucleo`): com Y = N^0,6 (mostradores d <= N^0,4, dentro de Bombieri-Vinogradov),
     |somaG(rampa Y) N - soma_n FaS((n+2)/Y)| / N < 0,01.
  P3 (`mostradores_BV`): somaG(rampa Y) N / N fica entre 1,25 e 1,39 (5% de SS).
  P4 (`FaS_tendsto`, `FaS_limitada`): FaS(w) fica a menos de 0,05 de SS para 50 <= w <= 251.
  P5 (`corteTenda_acima`, `corteTenda_abaixo`): o corte vale ln k até e^(l/2) e 0 a partir de e^l.
  CONTROLE (tem de falhar): trocar phi(d) por d em FaS dá limite 1, não SS; a diferença para
     somaG(rampa Y) N / N tem de ser maior que 0,2.
"""
import math, sys, time
import numpy as np

t0 = time.time()
N = 10**6
M = N + 2

# crivo: menor fator primo, mu, phi, Lambda
spf = np.zeros(M + 1, dtype=np.int64)
for i in range(2, M + 1):
    if spf[i] == 0:
        spf[i::i][spf[i::i] == 0] = i
mu = np.ones(M + 1, dtype=np.int64)
phi = np.arange(M + 1, dtype=np.int64)
Lam = np.zeros(M + 1, dtype=np.float64)
primes = np.nonzero(spf[2:] == np.arange(2, M + 1))[0] + 2
for p in primes:
    mu[p::p] *= -1
    mu[p * p::p * p] = 0
    phi[p::p] -= phi[p::p] // p
    q = p
    lp = math.log(p)
    while q <= M:
        Lam[q] = lp
        q *= p
mu[0] = 0

logs = np.zeros(M + 1)
logs[1:] = np.log(np.arange(1, M + 1))


def gV_rampa(Y):
    """T[m] = soma_{d | m} mu(d) * max(0, ln(m/(d*Y)))  para m = 0..M."""
    T = np.zeros(M + 1)
    D = int(M / Y)
    for d in range(1, D + 1):
        if mu[d] == 0:
            continue
        ms = np.arange(d, M + 1, d)
        val = logs[ms] - math.log(d * Y)
        val[val < 0] = 0.0
        T[ms] += mu[d] * val
    return T


def somaG_de_T(T):
    n = np.arange(1, N + 1)
    return float(np.sum(Lam[n] * T[n + 2]))


def FaS(w, usar_phi=True):
    D = int(math.floor(w))
    s = 0.0
    for d in range(1, D + 1, 2):
        if mu[d] != 0:
            den = phi[d] if usar_phi else d
            s += mu[d] / den * math.log(w / d)
    return s


SS = 2.0
for p in primes[1:]:
    SS *= 1.0 - 1.0 / (p - 1) ** 2
print("SS (produto até 1e6+2) = %.7f" % SS)

n = np.arange(1, N + 1)
somaGemeos = float(np.sum(Lam[n] * Lam[n + 2]))
print("somaGemeos N / N = %.6f" % (somaGemeos / N))

# P2, P3, controle
Y = N ** 0.6
T = gV_rampa(Y)
S = somaG_de_T(T)
# soma_n FaS((n+2)/Y): FaS muda devagar; calcula por blocos de w
ws = (n + 2) / Y
# tabela exata de FaS em todos os n (D <= 251: barato com soma acumulada por d)
Fa = np.zeros(N)
Fa_ctrl = np.zeros(N)
for d in range(1, int(M / Y) + 1, 2):
    if mu[d] == 0:
        continue
    val = np.log(ws / d)
    val[val < 0] = 0.0
    Fa += mu[d] / phi[d] * val
    Fa_ctrl += mu[d] / d * val
P = float(np.sum(Fa))
Pc = float(np.sum(Fa_ctrl))
print("Y = N^0.6 = %.1f, mostradores d <= %d" % (Y, int(M / Y)))
print("somaG(rampa Y) N / N        = %.6f" % (S / N))
print("soma FaS((n+2)/Y) / N       = %.6f" % (P / N))
print("diferença / N               = %.6f" % ((S - P) / N))
print("controle (phi -> d) / N     = %.6f" % (Pc / N))
p2 = abs(S - P) / N < 0.01
p3 = 1.25 < S / N < 1.39
ctrl = abs(S / N - Pc / N) > 0.2
print("P2:", "PASSOU" if p2 else "FALHOU")
print("P3:", "PASSOU" if p3 else "FALHOU")
print("CONTROLE:", "falhou como devia" if ctrl else "NÃO falhou (teste sem poder)")

# P4
dev = max(abs(FaS(w) - SS) for w in [50, 75, 100, 150, 200, 251])
print("max |FaS(w) - SS| em w = 50..251: %.5f" % dev)
for w in [10, 50, 100, 251, 1000, 10000]:
    print("   FaS(%6d) = %.6f" % (w, FaS(w)))
p4 = dev < 0.05
print("P4:", "PASSOU" if p4 else "FALHOU")

# P1, P5: corte em tenda com l = (ln(N+2))^c, c = 0,5
c = 0.5
ell = math.log(N + 2) ** c
T1 = gV_rampa(math.exp(ell / 2))
T2 = gV_rampa(math.exp(ell))
mostr = 2 * somaG_de_T(T1) - somaG_de_T(T2)
# vazamento direto: gV(corteTenda) m = soma_{k | m} corte(k) * mu(m/k), corte(k) = 0 para k >= e^l
ks = np.arange(1, int(math.exp(ell)) + 2)
lk = np.log(ks)
corte = lk - (2 * np.maximum(0, lk - ell / 2) - np.maximum(0, lk - ell))
V = np.zeros(M + 1)
for k, hk in zip(ks, corte):
    if abs(hk) < 1e-15:
        continue
    ms = np.arange(k, M + 1, k)
    V[ms] += hk * mu[ms // k]
vaz = somaG_de_T(V)
print("l = (ln(N+2))^0.5 = %.4f, e^(l/2) = %.2f, e^l = %.2f" % (ell, math.exp(ell / 2), math.exp(ell)))
print("mostradores(tenda)/N = %.6f, vazamento(tenda)/N = %.6f, soma/N = %.6f"
      % (mostr / N, vaz / N, (mostr + vaz) / N))
p1 = abs(mostr + vaz - somaGemeos) / somaGemeos < 1e-9
print("P1:", "PASSOU" if p1 else "FALHOU", " erro relativo = %.2e" % (abs(mostr + vaz - somaGemeos) / somaGemeos))
ok5 = True
for k in ks:
    lkk = math.log(k)
    hk = lkk - (2 * max(0, lkk - ell / 2) - max(0, lkk - ell))
    if lkk <= ell / 2 and abs(hk - lkk) > 1e-12:
        ok5 = False
    if lkk >= ell and abs(hk) > 1e-12:
        ok5 = False
print("P5:", "PASSOU" if ok5 else "FALHOU")
print("tempo: %.1f s" % (time.time() - t0))
