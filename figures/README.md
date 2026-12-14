# Reproduce the preprint figures

The scripts regenerate the six `.dat` tables used in the figures and write them into the
working directory. The stochastic simulation uses a fixed random seed.

| Script | Tables used in the paper |
| --- | --- |
| `sim_pooled.py` | `pooled_profiles.dat`, `pooled_grid.dat`, `pooled_convergence.dat` |
| `sim_general.py` | `general_rates.dat` |
| `sim_geometry.py` | `geometry_rates.dat` |
| `sim_stochastic.py` | `stochastic_rates.dat` |

From the repository root, using Python 3.12:

```sh
python3 -m venv .venv
.venv/bin/python -m pip install -r figures/requirements.txt
mkdir -p reproduced
cd reproduced
for figure in pooled general geometry stochastic; do
  ../.venv/bin/python "../figures/sim_${figure}.py"
done
for table in ../figures/*.dat; do
  cmp "$table" "$(basename "$table")"
done
```
