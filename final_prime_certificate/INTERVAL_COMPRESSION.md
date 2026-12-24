# Exact short-core interval acceleration

Original source: `modcover_free_height.cpp`. Accelerated source: `modcover_shortcore.cpp`. All base-search, parity, terminal congruence, and grouped-domain arguments are unchanged. This note checks the only change to the mathematical enumeration.

At a grouped-domain child of modulus N, after 256 odd time tests, consider each surviving choice of the seven fixed high bits. The program tries to find a unit u modulo N with c_i=|u x_i|_N between 1 and 200 for all seven fixed speeds. The search for u is an optimization, not a pruning rule. Failed alignment leaves this branch on the original exhaustive odd-time search. Every proposed u is either 1 or b times the inverse of an odd p-free entry with b odd and p not dividing b. Thus it is a unit. Individual sign changes of the core do not affect distances.

All odd times modulo N up to reflection are still enumerated implicitly, since multiplication by u permutes the odd times and commutes with reflection. For each short positive c=c_i, the good times t/N with integer t in [1,N/2] form the union (over 0≤k≤floor(c/2)) of inclusive integer intervals
`ceil((8k+1)N/(8c)) ≤ t ≤ floor((8k+7)N/(8c))`,
clipped to the search range. This is just the condition that c t/N belongs to [k+1/8,k+7/8]. Intersect the seven sorted unions by a two-pointer scan. At any omitted time at least one core speed is already strictly bad, so no condition can be imposed on the free eighth speed. At each remaining odd t, keep exactly the domain members e satisfying `8| (u t mod N)e |_N <N`; this is the required condition for the original rescaled core at the corresponding time. The resulting eighth domain is *identical* to the one obtained by scanning every odd time, not merely a relaxation. As a check, the unaccelerated solver was run at p = 293 and p = 311 with the same B; every counter it prints agrees with the accelerated run.

For the sizes in these runs, all interval endpoint products use signed 64-bit integers and all stored endpoints and moduli fit signed 32-bit integers.
