# Ancillary code and data

This repository contains the ancillary computational material accompanying the paper:

**“Involutions avoiding two patterns of length four”**  
Niccolò Castronuovo

The files support the computations and verifications described in the paper.

## Contents

- `rules/`: finite rules used in the enumeration.
- `systems/`: systems of equations used in the computations.
- `families.cpp`, `search_states.cpp`, `recurrences.cpp`: C++ programs.
- Python scripts: verification, exact computation, and related auxiliary routines.
- `finite_systems.pdf`: supplementary description of the finite systems.
- `classes.txt` and `rational_functions.txt`: computational data and results.
- `README.txt`: additional instructions supplied with the ancillary files.

## Requirements

The Python programs require Python 3 and `python-flint`.

The scripts `hand_rules.py`, `check_systems.py`, and `degrees.py` additionally require `sympy`.

The C++ programs are intended to be compiled with a C++17-compatible compiler, such as `g++`.

## Reproducing the computations

From the directory containing `run_all.py`, run:

```bash
python3 run_all.py
```

To repeat the computations and also perform the search for rules, run:

```bash
python3 run_all.py --search
```

The C++ source files can be compiled with a C++17 compiler. For example:

```bash
g++ -std=c++17 -O2 families.cpp -o families
g++ -std=c++17 -O2 search_states.cpp -o search_states
g++ -std=c++17 -O2 recurrences.cpp -o recurrences
```

The exact command-line options and usage of each program should be checked in the corresponding source file and in `README.txt`.

## Relation to the paper

This repository contains ancillary code and computational material associated with the paper cited above. It is not the paper's source file or bibliography.

## License

The software in this repository is distributed under the MIT License; see `LICENSE`.
