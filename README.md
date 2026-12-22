# Rank-unimodality of composition ideals in generalised subword order

**Baris Ari · BarisLabs**

For each finite list of positive integers, the counts of distinct generalised subwords by total weight rise weakly to a peak and then fall weakly. The host may be empty. The fold counts each distinct word once, irrespective of the number of embeddings.

[Source and explanation](https://hexagonmath.org/2612.05927v1) · [Earlier Lean release](https://github.com/barislabs/vatter-unimodality/tree/c80f5add42c1dacda49ad869366b3fa64190de61) · [Original question](https://dmtcs.episciences.org/en/articles/17543/download#page=7)

This branch contains the standalone Lean 4.36.0 port. The linked release retains
the original development and its historical verification instructions.
See [Vincent Vatter, Conjecture 2.6](https://dmtcs.episciences.org/en/articles/17543/download#page=7) for the original problem. See the
[metadata](vatter-unimodality/formalization.yaml) for attribution and the scope of the checks.

## Reproduce the proof

1. Compare the [challenge](vatter-unimodality/Challenge.lean) against the source. The challenge
   declares the targets with intentional proof holes.
2. With Elan installed, run the following commands from the repository root.

~~~sh
cd vatter-unimodality
lake exe cache get
lake build Challenge Solution
~~~

3. Inspect the [solution](vatter-unimodality/Solution.lean) and [Comparator targets](vatter-unimodality/comparator.json).
   The build checks the modules. Palomar compares the declarations separately.

Baris Ari directed the research. OpenAI Codex agents developed and checked the
proof and prepared the port. No independent human review or priority claim is implied.
