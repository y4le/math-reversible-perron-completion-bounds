# What a measured block tells us about a hidden network

Yale Thomas

This is a companion to *[Perron roots of reversible Markov
completions](reversible-perron-completion-bounds.md)*
([PDF](reversible-perron-completion-bounds.pdf)).

> **Author and AI disclosure.** Yale Thomas is an amateur, not a trained mathematician. This
> work was developed with heavy AI assistance from the Gemini, Claude and Codex model families,
> covering conjectures, proofs, Lean 4 checks, calculations, review and writing. It has not
> been peer-reviewed by human mathematicians. The author is responsible for the results and
> text.

## A network with missing states

A transition table describes the chance of moving from each state to any other in one step.
A stationary mix is a distribution of mass that stays fixed under those moves. The table is
reversible for that mix when the flow in each direction between two states is the same.
For example, a state holding twice the mass can send the same flow back with half the
transition probability.

Some states are marked. Their masses and the flows among them are measured. Each marked
state has a multiplier above one, and every hidden state has multiplier one. Repeating
the weighted transitions has a largest growth factor, called the *Perron root*.
The paper finds its exact range over all reversible networks with the measured data,
allowing the hidden states and their connections to vary.

For each mark, the mass and measured flows determine how much flow goes to hidden
states. The total hidden mass then determines how much flow stays among those states.
The two endpoint networks use the same totals and arrange the hidden flow differently.

![Both constructions keep the gray measured block. The quotient puts all hidden mass in
one cell. The upper construction gives each mark a private returning neighbor and lets
any leftover hidden mass stay put.](figures/perron-completion-extremizers.svg)

## The endpoints and every value between them

The lower endpoint is the growth factor of the table formed by treating all hidden
states as a single group. A calculation on this smaller table uses the same value
at each hidden state. The full table allows those values to vary, so its best value
can only be higher.

The upper construction gives each mark a neighbor that returns to that mark with
certainty. It assigns the rest of the hidden mass to a state that stays put. The
proof bounds the contribution from each hidden connection by a square. The upper
construction makes those squares vanish at its best vector and reaches the bound.

The lower construction can be spread over the same states as the upper one. This
keeps all state masses fixed. Mixing the two flow tables then moves the growth
factor continuously from one endpoint to the other. If there are $k$ marks, at
most $2k+1$ states are needed to attain any value in the interval.

## When all states must communicate

When hidden states have positive total mass and the grouped table is connected,
every value strictly below the upper endpoint
and at or above the lower endpoint is possible in a connected network. The
upper endpoint remains the supremum. When some flow stays among hidden states,
no connected table attains that endpoint. Without such flow, a connected table
attains it exactly when the components of the upper construction all have the
same growth factor. One private neighbor from each component can then be
identified with the others to connect the network.

If the underlying graph is prescribed, the interval still bounds the answer.
Reaching its endpoints may require connections the graph does not allow.

## Two markings of the same ring

In a six-state ring, each state stays put half the time and moves to each neighbor
a quarter of the time. Mark two nonadjacent states and give each a multiplier of
two. The measured masses and flows agree whether the marks are opposite or
two steps apart. Opposite marks attain the lower endpoint, about $1.390$.
Marks two steps apart give about $1.427$. At these measurements the upper
endpoint is about $1.618$. Connected networks come arbitrarily close to it.

![The left and middle dots mark the two placements on the ring. The right endpoint
is filled when all reversible networks are allowed and open when the network must
be connected. The horizontal scales are the same.](figures/perron-completion-interval.svg)

## What was checked

Lean 4 checks the interval for the Rayleigh maximum and the bound on the number
of states. It also checks special cases and the examples for two marks. The
paper identifies that maximum with the Perron root and proves the connected
endpoint criterion and the optimization results for partial measurements.
The verifier checks the examples in exact and high-precision arithmetic.
