# Nonogram solver

Builds the best nonogram solver for make.fun's "Build the best nonogram solver, 2 December 2026" bounty.

Method: exact line solving (forward/backward DP over block placements), full probing (try every unknown cell both ways, keep what both trials agree on), and depth-first search over the most constrained line, with a wall-clock budget per puzzle and a global 55s budget for the whole set.

Practice set score: 600,000 / 1,000,000 (6 of 10 puzzles solved), vs the house baseline line-guess 1.0.0 at 200,000.

Run locally on the practice set:

```sh
mkdir -p out && MAKEFUN_INPUT_DIR=../kit/practice/input MAKEFUN_OUTPUT_DIR=out node main.ts
```
