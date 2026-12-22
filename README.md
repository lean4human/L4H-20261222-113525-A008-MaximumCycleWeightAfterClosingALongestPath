# Maximum cycle weight after closing a longest path

## Original statement

Let $P$ be a longest path with $p$ edges and $C$ a longest cycle with $c$ edges in a finite simple $k$-connected graph, where $k\ge 2$. Add an edge $f$ joining the endpoints of $P$ and duplicate every edge common to $P$ and $C$. Give $f$ weight $c-p$ and every other edge weight one. Every simple cycle in the resulting multigraph, including a cycle of two parallel edges, has total weight at most $c$.

## Source or original work

Xingzhi Zhan, Intersection of a longest path and a longest cycle in a k-connected graph, arXiv preprint 2612.14683, version 1, December 2026. Section 2, page 2, equation (1).

## Definitions and assumptions

All graphs are finite and simple. A detour is a longest path and a cummerbund is a longest cycle.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Intersection of a longest path and a longest cycle in a k-connected graph

https://arxiv.org/pdf/2612.14683v1

File SHA-256: 5fe28b8577a7fba52a5ae5070ace55afef3a0cd71cd6857eb61c60e9961b62af

Section 2, page 2, equation (1)

$\operatorname{wt}(D)\le c$ for every cycle $D$ of $G\prime$.
