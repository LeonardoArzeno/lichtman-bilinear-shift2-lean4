#!/usr/bin/env bash
# Rodar no WSL. Projeto ~/gemeos_paperlib (Lean 4.36.0, Mathlib + PaperLib).
# Uso: compila.sh Arquivo.lean          (compila)
#      compila.sh -m Arquivo.lean       (compila e grava o módulo Arquivo.olean em h1_lichtman/modulos)
# Módulos importáveis: eh_longa/modulos, cota_vazamento/modulos e h1_lichtman/modulos.
H=/mnt/c/Users/Leo/Desktop/rieman/h1_lichtman
R=/mnt/c/Users/Leo/Desktop/rieman/cota_vazamento
E=/mnt/c/Users/Leo/Desktop/rieman/eh_longa
cd ~/gemeos_paperlib && export PATH=$HOME/.elan/bin:$PATH
mkdir -p $H/modulos
if [ "$1" = "-m" ]; then
  f=$2; b=$(basename $f .lean)
  time LEAN_PATH=$E/modulos:$R/modulos:$H/modulos lake env lean --root=$H -o $H/modulos/$b.olean $H/$f
else
  f=$1
  time LEAN_PATH=$E/modulos:$R/modulos:$H/modulos lake env lean $H/$f
fi
echo "rc=$?"
