#!/usr/bin/env bash
# Rodar no WSL. Projeto ~/gemeos_paperlib (Lean 4.36.0, Mathlib + PaperLib).
# Uso: compila.sh Arquivo.lean          (compila)
#      compila.sh -m Arquivo.lean       (compila e grava o módulo Arquivo.olean em cota_vazamento/modulos)
# Módulos importáveis: eh_longa/modulos (SomaDeMobiusComLog, SerieSingular, MostradoresNucleo,
# GemeosDaEHLonga, CorteSuave) e cota_vazamento/modulos.
R=/mnt/c/Users/Leo/Desktop/rieman/cota_vazamento
E=/mnt/c/Users/Leo/Desktop/rieman/eh_longa
cd ~/gemeos_paperlib && export PATH=$HOME/.elan/bin:$PATH
mkdir -p $R/modulos
if [ "$1" = "-m" ]; then
  f=$2; b=$(basename $f .lean)
  time LEAN_PATH=$E/modulos:$R/modulos lake env lean --root=$R -o $R/modulos/$b.olean $R/$f
else
  f=$1
  time LEAN_PATH=$E/modulos:$R/modulos lake env lean $R/$f
fi
echo "rc=$?"
