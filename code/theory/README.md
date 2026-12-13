# Numerical checks of the theory

Run from this folder (needs numpy and scipy). check_env.py and check_more.py read check_frontier.py / check_env.py via exec, so keep them together.

- check_frontier.py: closed-form pairwise frontier vs symmetric LP; non-symmetric pairwise LP on one orbit.
- check_env.py: Lemma (largest permutation distance) by enumeration, n <= 6; envelope formula vs LP with one constraint per permutation, n <= 5, all m.
- check_more.py: envelope vs LP over arbitrary (non-symmetric) rules on one orbit, n <= 4; option bound sanity check.
- check_opt.py: tightness of the order-induced option bound, V <= eps * osc(D) / 4.
- frontier_table.py: Table 1 of the paper (n = 10, Exp(1) fees, 4000 profiles, seed 2026).
