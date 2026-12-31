Ancillary files for "Involutions avoiding two patterns of length four"

The programs in Python need the package python-flint; hand_rules.py, check_systems.py and degrees.py also need sympy.  The
optional argument n is the length up to which a program compares with exhaustive enumeration.  All other comparisons are exact.
A program ends with a nonzero exit status if a check fails.

To repeat all the checks:   python3 run_all.py            (python3 run_all.py --search also repeats the search for the rules)
The file classes.txt lists the 65 classes, and the two classes with one pattern, with the number of the theorem, the rule, the system and the program that checks the result.

The procedure (Sections 3-5) and the rules of Section 6.2
  families.cpp              Step 1: the program families; usage and format of the output are explained at the beginning of the file
  rules/                    the finite rules of the 54 classes of Theorem 5.1, of the classes of Remark 5.7 (one pattern, 2341 or 2431),
                            and of {1234,1324}, {1243,1432}, {1324,1432}.
                            The name of a file consists of the patterns to which the program was applied; for the classes marked with
                            a circle in Table 2 this is the class obtained by reverse-complement.  Command:
                                ./families 1 2 500 PATTERN PATTERN          (or ./families 1 2 500 PATTERN)
                            and for {1234,1243}, {1234,1324}, {1234,2143}, {1243,1324}, {1243,2134} with the environment
                            variable NODES=1 (no descents)
  check_rules.py [n]        compares the rules with exhaustive enumeration
  solve_rules.py            Steps 2 and 3: solves the equations of these 56 rules exactly and compares the solutions with the formulas
  solve_1432_2143.py        the same for the class {1432,2143} (called by solve_rules.py)

Sections 6.1 and 6.2
  hand_rules.py [n]         compares the rules proved by hand with exhaustive enumeration, and verifies their solutions exactly.  Checks
                            the identities in the proof of Theorem 6.9, and compares its formula with the numbers given by the rule of
                            Theorem 6.8 up to length 40.  Verifies Corollary 7.1 and the example of Section 3.5

Section 6.3
  finite_systems.pdf        description of the program search_states, with a proof that the equations are correct
  search_states.cpp         the program; usage and format of the output are explained at the beginning of the file
  systems/                  the systems of equations of the five classes of Section 6.3, and those of 33 classes of Section 5; the file
                            rational_functions.txt contains the functions F(x,y) of {1243,3214}, {1243,4231}, {1324,4231}
  check_systems.py [n]      compares the systems with exhaustive enumeration, solves them exactly, verifies the solutions in the
                            equations and compares them with the formulas
  The systems were obtained with
      ./search_states OUT PATTERN PATTERN                      (all classes except the following three)
      ./search_states OUT -one -t 7 1234 2143
      ./search_states OUT -one -fix -t 8 1234 3214             (reverse-complement of {1234,1432})
      ./search_states OUT -one -fix -t 8 1243 3214

All formulas
  check_formulas.py [n]     transcription of all generating functions of the paper, compared with exhaustive enumeration by length
                            and, where possible, by descents (standard library only)
  formulas_exact.py         the same formulas, evaluated exactly (used by the other programs)
  exact.py                  exact arithmetic with square roots, solution of the systems and of the rules (used by the other programs)
  degrees.py                the degrees of the algebraic functions F(x,1) in Table 1

Section 7
  recurrences.cpp           the test mentioned after Question 7.3
