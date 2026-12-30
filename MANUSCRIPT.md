# When do cyclic mirror decks require eight points?

Kangsu Kim · KΛRMA Research · ORCID [0009-0003-3133-8151](https://orcid.org/0009-0003-3133-8151) · [KARMA082@proton.me](mailto:KARMA082@proton.me)

2026-12-30 · Version 1.0.0 · Preprint, not peer reviewed

DOI [10.5281/zenodo.25771350](https://doi.org/10.5281/zenodo.25771350)

## Abstract

Take a cyclic word of zeros and ones. For every pattern of positions, count how often the pattern occurs in the word and how often it occurs in the reversed word, and keep only the sum of the two counts. How large must the patterns be before these sums determine the word up to rotation and reflection? We answer this for every length $n$. Patterns of eight points always suffice. Seven points suffice as well, except when $n$ belongs to an explicit list of factorization types. The smallest lengths that need eight points are $2520$, $2880$, $3150$ and $3600$, and the smallest odd one is $121275$. The classification is proved in Lean 4 for all $n\ge1$, starting from the definition of the counts.

## 1 The classification

Write $C_n=\mathbb Z/n\mathbb Z$. A word is a function $f:C_n\to\lbrace0,1\rbrace$, and $\bar f(x)=f(-x)$ is its reflection. For a list $P$ of offsets put

$$d_f(P)=\sum_{x\in C_n}\ \prod_{t\in P} f(x+t),\qquad D_f(P)=d_f(P)+d_{\bar f}(P).$$

The numbers $d_f(P)$ with $|P|\le k$ form the directed deck of $f$ through $k$. The numbers $D_f(P)$ with $|P|\le k$ form its mirror deck through $k$. Repeated offsets in $P$ change nothing, because $f$ takes the values 0 and 1. Two words are congruent if one is a translate of the other or of its reflection. Congruent words have the same mirror decks.

Let $R(C_n)$ be the least $k\ge0$ such that equality of the mirror decks through $k$ implies congruence. A collision is a pair of noncongruent words on $C_n$ whose mirror decks agree through seven. We call $n$ positive if a collision exists, so $n$ is positive exactly when $R(C_n)\ge8$.

Write $n=2^aM$ with $M$ odd. Let $d$ be the number of distinct primes dividing $M$, let $w$ be the number of prime factors counted with multiplicity, and let $t$ be the sum of $\min(2,v_\ell(M))$ over the primes $\ell$ dividing $M$.

**Theorem 1.** For every $n\ge1$ one has $R(C_n)\le8$. Equality holds if and only if $n$ satisfies the condition in the middle column of Table 1.

**Table 1. Orders with reconstruction number eight**

| $a$ | Positive orders | Primitive among them |
|---|---|---|
| $0$ | $L_7$, or $w\ge8,\ d\ge4,\ t\ge6$ | $L_7$ or $L_8$ |
| $1$ | $d\ge3,\ w\ge5$, neither $E$ nor $F$ | $w=5$, or $M=3^4uv$ with $5\le u<v$ |
| $2$ | $d\ge3,\ w\ge5$ | $w=5$ and ($E$ or $F$) |
| $3$ | $d\ge3,\ w\ge4,\ M\ne15p^2$ for $p\ge7$ | $w=4$ |
| $4$ | $d\ge2,\ w\ge4,\ M\ne3^3q$ | $p^3q$ with $p\ge5$; $p^2q^2$; $15p^2$ with $p\ge7$; $3^4q$ |
| $5$ | $d\ge2,\ w\ge4$ | $M=3^3q$ |
| $\ge6$ | $d\ge2,\ w\ge3$ | $a=6,\ w=3$ |

Different letters $p,q,u,v$ in the table stand for different odd primes. The letter $E$ means $M=15p^e$ with $p\ge7$ and $e\ge1$, and $F$ means $M=3^3uv$ with $5\le u<v$. For odd orders the lists are given by the exponents of $M$ in decreasing order. The list $L_7$ consists of $1111111$, $211111$, $22111$ and $2221$, together with $31111$ and $3211$ when the cubed prime is at least seven. The list $L_8$ consists of $41111$ and $4211$ with the fourth power on 3 or 5, and of $3311$ with the cubes on 3 and 5.

For example $2520=2^3\cdot3^2\cdot5\cdot7$ has $a=3$, $d=3$ and $w=4$, so it needs eight points. The order $5880=2^3\cdot15\cdot7^2$ has the same exponents. It is the exception $15p^2$ in the row $a=3$, and seven points suffice there.

Positive orders are rare at first. There are 5981 of them up to 200000. In the long run almost all orders are positive. Every $n$ whose odd part has seven distinct prime factors is in the table, and by a theorem of Hardy and Ramanujan [11] the number of distinct prime factors of a typical integer tends to infinity.

A positive order is primitive if none of its proper divisors is positive. The last column of Table 1 lists the primitive orders. It belongs to the arithmetic of Section 2.

## 2 Two factorization tests

The table has a shorter equivalent form.

**Proposition 2.** An even order $n$ is positive if and only if it can be written as

$$\mathrm{(A)}\qquad n=mhk,\quad m\ge4,\quad h=guv\ \text{odd},\quad g,u,v>1,\quad \gcd(u,v)=1,\quad k\ge12\ \text{even},\quad \gcd(h,k)=1.$$

An odd order is positive if and only if, for odd primes $p,A,B,q,C,D$ with $A\ne B$ and $C\ne D$,

$$\mathrm{(O)}\qquad n=m\cdot(pAB)\cdot(qCD),\quad m\ge7,\quad \gcd(pAB,qCD)=1.$$

The primitive orders are those in the last column of Table 1. The four smallest positive orders are $2520$, $2880$, $3150$ and $3600$. The smallest odd one is $121275$.

In both forms $m$ may share primes with the other factors. In (O) the prime $p$ may equal $A$ or $B$, and $q$ may equal $C$ or $D$.

*Reduction to a finite check.* Both tests are preserved when $n$ is multiplied by an integer, since the new factor can be absorbed in $m$. If an odd order satisfies (O), then its even multiples satisfy (A) with $h=pAB$ and $k=2qCD$. In (A) keep one prime from each of $g,u,v$ and move the rest into $m$. Replace $k$ by an even divisor that is still at least 12 and is minimal with this property. The possible values are

$$k\in\lbrace12,16,18,20,30,50\rbrace\qquad\text{or}\qquad k=2r\ \text{with}\ r\ge7\ \text{prime}.$$

To see this, write $k=2r$. A prime factor of $r$ that is at least 7 suffices alone. Otherwise $r$ has only the primes 2, 3, 5, and removing any of them must give a number below 6. This leaves $r=6,8,9,10,15,25$. In the same way a minimal $m$ is $4,6,9$ or a prime at least 5 in (A), and $9,15,25$ or a prime at least 7 in (O). Every minimal factorization therefore has $a\le6$ and $w\le8$.

The table is also preserved under multiplication. For odd orders $L_7$ implies $d\ge4$ and $t\ge6$, and these inequalities persist. Doubling an odd positive order gives $d\ge4$ and $w\ge7$. In the even rows, a multiple of a positive order by an odd prime cannot be one of the excluded shapes. For $E$, every divisor that keeps all three primes still has shape $E$, and for the other exceptions deleting a prime makes $w$ too small. On doubling, only the exclusions in the rows $a=3$ and $a=4$ need attention, and neither can come from the preceding row.

A table order that is minimal under divisibility has $a\le6$. For even orders with $w\ge9$ one can lower a repeated exponent, or delete a prime when all are distinct, and stay in the table. In the row $a=1$ one keeps a second copy of 3 or 5 when this is needed to avoid $E$. For odd orders with $w\ge9$ one lowers an exponent above two if there is one, and otherwise some deletion keeps $d\ge4$ and $t\ge6$. So it is enough to compare the tests with the table, and the last column with single-prime deletions, for $a\le7$ and $w\le9$. Both sets of orders are closed under multiplication, and all their minimal elements lie in this range. So if they agree in the range, they agree for every $n$.

Primes that are at least 7 play the same role in both tests. A factor with such a prime divisor passes every threshold in (A) and (O), and Table 1 treats only the primes 3 and 5 separately. The check therefore uses the odd primes $3,5,7,11,13,17,19,23$. If $M$ has seven or more distinct primes, take the largest of seven of them as $m$ and split the others into two triples. This gives (O), and (A) for even multiples, and the table contains these orders as well. Among them only the product of seven distinct odd primes is primitive. If $M$ has at most six distinct primes, all placements of 3 and 5 and all exponents occur in the enumeration. There are 194,480 cases and no discrepancies. An independent sieve over $n\le200000$ finds 5981 positive orders, of which 3071 are primitive, again without discrepancies. It also shows the four smallest orders.

For the smallest odd order, note that each triple in (O) contains a prime at most twice and that the triples are coprime. Their product is at least $3^2\cdot5^2\cdot7\cdot11=17325$. With $m\ge7$ this gives $n\ge121275$, and $121275=7\cdot(3\cdot3\cdot11)\cdot(5\cdot5\cdot7)$ attains the bound. ∎

## 3 Directed decks and the upper bound

Let $\hat f(x)=\sum_y f(y)\zeta^{xy}$, where $\zeta$ is a primitive root of unity of order $n$. A frequency $x$ is occupied if $\hat f(x)\ne0$. For a list $P$ of frequencies with sum zero put $W_f(P)=\prod_{x\in P}\hat f(x)$. By Fourier inversion, the directed decks of $f$ and $g$ agree through $k$ if and only if $W_f(P)=W_g(P)$ for all zero-sum lists of length at most $k$. The mirror decks agree through $k$ if and only if the sums $W_f(P)+W_{\bar f}(P)$ and $W_g(P)+W_{\bar g}(P)$ agree for these lists. Note that the transform of $\bar f$ at $x$ is $\hat f(-x)$.

**Proposition 3.** For every $n\ge1$, two words whose directed decks agree through four are translates of each other.

*Proof.* Write $n=2^aM$ with $M$ odd and put

$$B_f(x)=\sum_{i=0}^{M-1} f(x+2^ai)f(x-2^ai).$$

The terms $i$ and $M-i$ coincide, so only $i=0$ is unpaired. Hence $B_f(x)\equiv f(x)\pmod2$ and $B_f(x)^2\equiv f(x)\pmod4$.

Lists of length two give $|\hat f|=|\hat g|$, so $f$ and $g$ have the same occupied frequencies. Let $\lambda=\hat g/\hat f$ there. Lists of length four show that $\lambda(x)\lambda(y)$ depends only on $x+y$. Let $3^b$ be the highest power of 3 that divides the order of an occupied frequency. Replacing $g$ by a translate, we may assume that $\lambda(x)=\lambda(y)$ for any two occupied frequencies whose difference has prime-power order, unless $b\ge1$ and this order is $3^b$.

Choose $T$ such that $xT=0$ holds exactly for the frequencies $x$ whose order is not divisible by $3^b$, or take $T=0$ if $b=0$. Then $f$ and $g$ have period $3T$. Expanding in Fourier series, and using the relations for $\lambda$, one finds for all $x,y$

$$\sum_{j=0}^{2} B_f(x+jT)B_f(y+jT)=\sum_{j=0}^{2} B_g(x+jT)B_g(y+jT).$$

For $x=y$ this identity modulo 4 says that the rows $(f(x),f(x+T),f(x+2T))$ and $(g(x),g(x+T),g(x+2T))$ contain the same number of ones. Modulo 2 it says that any two rows of $f$ have the same inner products, with all three cyclic shifts, as the corresponding rows of $g$ up to parity. Choose a row of $f$ that is not constant. After one common rotation the corresponding row of $g$ is equal to it, and the inner products with this row then determine all other rows. So $g$ is a translate of $f$. If all rows of $f$ are constant, the first statement already gives $f=g$. ∎

This is `Classification.directed4`. The statement concerns the directed problem and has a history of its own. For odd $n$ it follows from a theorem of Grünbaum and Moore [9]. Pebody treated odd cycles in [2] and conjectured there that four points also suffice for even $n>10$. A Lean proof of Pebody's conjecture for even $n>10$ is public in [3]; an earlier proof candidate is [6]. The argument above is a different one, and with it the classification rests on this package and Mathlib alone.

**Proposition 4.** Let the mirror decks of $f$ and $g$ agree through $k\ge2$ and let $a+b\le k$. Then the directed decks of $f$ and $g$ agree through $a$, or those of $f$ and $\bar g$ agree through $b$.

*Proof.* Lists of the form $(x,-x)$ give $|\hat f(x)|=|\hat g(x)|$. For a zero-sum list $P$ of length at most $k$ the pairs $W_f(P),W_{\bar f}(P)$ and $W_g(P),W_{\bar g}(P)$ therefore have the same sum and the same product. Hence $W_f(P)$ equals $W_g(P)$ or $W_{\bar g}(P)$. Suppose that both conclusions fail. Then there are zero-sum lists $P,Q$ with $|P|\le a$ and $|Q|\le b$ such that $W_f(P)\ne W_g(P)$ and $W_f(Q)\ne W_{\bar g}(Q)$. It follows that $W_f(P)=W_{\bar g}(P)$ and $W_f(Q)=W_g(Q)$, and both values are nonzero because the words have the same occupied frequencies. The joined list $PQ$ has length at most $k$. So $W_f(P)W_f(Q)$ equals $W_g(P)W_g(Q)$ or $W_{\bar g}(P)W_{\bar g}(Q)$. Cancelling the common factor contradicts the choice of $P$ or of $Q$. ∎

With $a=b=4$ and Proposition 3, equality of the mirror decks through eight implies congruence, so $R(C_n)\le8$. Now take $a=3$ and $b=4$, and then the reverse. For a collision this shows that the directed decks of all four words $f,\bar f,g,\bar g$ agree through three. The Lean versions are `Classification.reconstruct8` and `Classification.gate`.

## 4 Constructing collisions

The construction refines the two-axis construction of Domina and Ceriotti [1, Supplement S1]. This section shows that the orders in (A) and (O) are positive. Put $h=guv$ in both cases, with $(g,u,v)=(p,A,B)$ in (O), so that $n=mhk$ with $k=qCD$ in (O). Write each point uniquely as $z=l+ms$ with $0\le l<m$ and $s$ modulo $hk$. We call $l$ the layer of $z$. Let $I_{b,c}(s)=1$ if $s\bmod b<c$, and $0$ otherwise.

For bits $i,j$ define a word $f_{ij}$ as follows. On layer 0 it is $I_{gu,g}(s)$, and on the layers $1$ and $m-1$ it is $I_{gv,g}(s+i)$. The remaining layers carry a second core.

- In the even case let $k=2r$ and let $K$ be the set $\lbrace0,\ldots,r-1\rbrace$ with $2$ replaced by $r+2$. The word is $1_K(s)$ for $j=0$ and $1_K(-1-s)$ for $j=1$.
- In the odd case the word is $I_{qC,q}(s+1)$ on the layers $2$ and $m-2$, and $I_{qD,q}(s+2j)$ on the other remaining layers.

The pair $f_{00},f_{10}$ is a collision.

**The decks agree through seven.** The reflection $z\mapsto mb-z$ interchanges the values of both bits $i$ and $j$ when $b\equiv g-1$ modulo $h$ and, modulo $k$, $b$ is $0$ in the even case and $q-2$ in the odd case. Such a $b$ exists because $\gcd(h,k)=1$. For a fixed starting layer the Chinese remainder theorem splits the difference of the two mirror counts into

$$A_0B_0+A_1B_1-A_1B_0-A_0B_1=(A_0-A_1)(B_0-B_1),$$

where $A_i$ and $B_j$ count the admissible starting points on the first and on the second core. A list of at most seven offsets places at most three of them on one of the cores. On a core built from intervals, three offsets either all move together or contain one type of interval only once. Modulo $g$, respectively $q$, that single interval contains every residue once, so the count does not depend on the bit. On the core $K$, translation by $r$ complements the word. Adding the count for the complement removes the cubic term and leaves correlations of two points, which reflection preserves. In every case one of the two factors is zero.

**Some list of eight offsets separates.** Choose $J$ with $vkJ\equiv1$ modulo $u$ and put $c=1+gvkJ$. Compare the lists that begin with $(0,m\tau,1,1+m)$ for $\tau=1$ and for $\tau=c$, continued by $(2,2+m,2+(r+2)m,2+(r+4)m)$ in the even case and by $(2,2+m,3+m,3+2m)$ in the odd case. A start outside layer 0 contributes the same amount to both lists, since $c\equiv1$ modulo $gv$ and modulo $k$. On layer 0 the first core gives the counts $g-1$ and $g-2$ for $\tau=1$, and zero for $\tau=c$. The second core gives different counts for the two bits, namely $q-1$ and $q-2$ in the odd case, and zero and a positive number in the even case. So the difference $D_{f_{00}}-D_{f_{10}}$ takes different values on the two lists, and at least one list separates the words. In particular they are not congruent.

The Lean theorem is `Construction.table1_implies_mirror7_collision`. It starts from the table, passes to a divisor of the form (A) or (O), constructs the words above and transfers the collision to all multiples.

## 5 What a collision forces

Let $f,g$ be a collision and let $S$ be the common set of occupied frequencies. Put $\lambda(x)=\hat g(x)/\hat f(x)$ and $\mu(x)=\hat g(-x)/\hat f(x)$ on $S$. These are the ratios of $g$ and of $\bar g$ to $f$.

**Exchange.** Let $U,V$ be lists in $S$ with the same sum and with $|U|+|V|\le7$. Then

$$\prod_{x\in U}\lambda(x)=\prod_{y\in V}\lambda(y)\qquad\text{or}\qquad\prod_{x\in U}\mu(x)=\prod_{y\in V}\mu(y).$$

This follows as in the proof of Proposition 4, applied to the zero-sum list formed by $U$ and $-V$.

**Two failing sums.** We say that $\lambda$ fails at $s$ if $x+y=x'+y'=s$ for some occupied frequencies with $\lambda(x)\lambda(y)\ne\lambda(x')\lambda(y')$. The proof of Proposition 3 uses the four-deck only for sums of prime-power order. So $\lambda$ fails at some $s$ of order $p^i$, and $\mu$ fails at some $s'$ of order $q^j$. We choose $i$ and $j$ as small as possible. Exchange then gives three facts.

1. The difference $s'-s$ is not a sum of at most three occupied frequencies. Otherwise $s'$ is the sum of two lists of length at most five with different products of $\lambda$. It is also the sum of two pairs with different products of $\mu$. Exchange between the pairs and the longer lists forces all four products of $\lambda$ to be equal, a contradiction.
2. The primes $p$ and $q$ are different.
3. No occupied frequency has an order divisible by $p^iq^j$.

The Lean names in `Classification` are `Exchange.separate`, `noSame` and `separateLevels`. The rest of the proof shows that a word with two such failures can exist only for the orders in Table 1.

**Odd orders.** Occupied frequencies come in complete classes of equal order, because the Galois group of the cyclotomic field permutes them. The two failures supply four occupied orders, two divisible by $p$ and two divisible by $q$. If one of the four orders divided the least common multiple of the other three, a sum of three occupied frequencies would compete with the two failures. So each of the four orders has a private prime power, and this produces the two coprime triples in (O). It remains to exclude a cofactor $m<7$. For $m=1$ a binary word cannot vary along both components on the same rectangle. For $m=3$ and $m=5$ the four types of rows would have to occupy different orbits of a reflection on a cycle of length $m$, but there are only two or three orbits. The small cases are treated in the modules `Shape`, `Grid`, `Slice` and `Reflect` of `FourierDeck`. For odd $n$, `FourierDeck.odd_complete` proves that (O) holds if and only if a collision exists.

## 6 Even orders

The proof for even orders treats the primes as parameters, and no list of possible supports enters. It has three tools.

**Passing to a quotient.** Let $\lambda$ fail at order $p^i$ with $i$ minimal. After a translation of $\bar g$, the ratio $\mu$ depends only on $p^{i-1}x$. It is also multiplicative, in the sense that $\mu(x)\mu(y)=\mu(z)$ whenever $x,y,z$ are occupied and $p^{i-1}(x+y-z)=0$. So on this quotient $\mu$ behaves like a character, and a failure of $\mu$ has little room left. The same holds with the roles of $\lambda$ and $\mu$ exchanged. This step is `Classification.lowPass`.

**Counting changes in short rows.** Suppose that $A,B,C$ are shifts of pairwise coprime orders and that every occupied frequency is trivial on at least two of them. If the frequencies that are trivial on all three have order at most two, then $f$ is constant along at least one of the three shifts. The proof sums $f$ over boxes spanned by the three shifts. The sums take at most two values, but places at which $f$ changes along different shifts have different sums. A variant compares row sums along two shifts of coprime orders. Under a similar condition on the support, they do not both change in the direction of the same prime at the same place. These are `Classification.twoSlots` and `Classification.splitDisjoint`.

**Reading antiperiodic rows.** If $f$ has period $2\ell$ along a shift, the differences $f(y+\ell)-f(y)$ form a sequence with values in $\lbrace-1,0,1\rbrace$ that changes sign after $\ell$ steps. The absolute values of $\hat f$ determine its autocorrelations. For $\ell=4$ and for $\ell=6$, under side conditions supplied by the support, the autocorrelations at lags 0 and 1 determine the sequence up to a shift. So $f$ and $g$ or $f$ and $\bar g$ agree on such rows after a translation, and the failure disappears. The finite statements are `Witness20580.row8` and `Classification.rotate12`. Both are finite checks inside Lean.

Table 2 lists the theorems obtained in this way, all in the namespace `Classification`. Each says that a word on $C_n$ is determined up to congruence by its mirror deck through seven.

**Table 2. Even orders without a collision**

| Orders | Theorem | Orders | Theorem |
|---|---|---|---|
| at most one odd prime | `atMostOne` | $2\cdot3^3uv$ | `familyF` |
| at most two odd primes, $a\le3$ | `atMostTwo` | $2pqrs$ | `squareFour` |
| $2^apq$ | `simplePair` | $4pqrs$ | `fourSquare` |
| $30p^e$, $p\ge7$ | `thirty` | $120p^2$, $p\ge7$ | `familyE` |
| $2^apqr$, $a\le5$ | `squareThree` | $16p^2q$ and $32p^2q$ | `pairFive` |
| $2p^2qr$ | `doubleThree` | $16\cdot3^3q$ | `cubePair` |
| $4p^2qr$ | `fourDouble` | | |

The Lean statements are slightly more general, because in most of them the exponents are upper bounds. Every even order outside Table 1 satisfies the hypotheses of at least one of these theorems, and no order inside the table does. For instance $5880=120\cdot7^2$ falls under `familyE`. The case split for an arbitrary order is `Classification.Canonical.necessary`. It uses the seven largest odd exponents. Ties between equal exponents do not matter, because each exceptional clause of Table 1 names a prime whose exponent is strictly the largest.

Together with Sections 3 to 5 this proves Theorem 1.

## 7 The Lean theorem

Lean 4.37.1 proves Theorem 1 for every $n\ge1$ in `Classification.allNatural`.

```lean
theorem allNatural : ∀ n : ℕ, 1≤n →
    (Construction.PosTable1 n ↔ Construction.Mirror7 n) ∧
    (Construction.PosTable1 n ↔ FourierDeck.Mirror7Collision n) ∧
    (Construction.Reconstructs n 7 ↔ ¬Construction.PosTable1 n) ∧ Construction.Reconstructs n 8
```

The definitions are the following. The last one belongs to the namespace `FourierDeck` and the others to `Construction`.

```lean
def met (n : Nat) (f : Nat → Nat) (xs : List Nat) := moment n (fun x i => f (i+x)) xs
def D (n : Nat) (f : Nat → Nat) (p : List Nat) := met n f p + met n (flip n f) p
def deck (hn : 0<n) (X : ZMod n → Bool) (p : List Nat) := D n (read hn X) p
def Same7 (h : 0<n) (X Y : ZMod n → Bool) := ∀ P : List Nat, P.length≤7 → deck h X P=deck h Y P
def Cong (hn : 0<n) (X Y : ZMod n → Bool) : Prop :=
  ∃ t : Nat, (∀ i, read hn X i=read hn Y (i+t)) ∨ (∀ i, read hn X i=flip n (read hn Y) (i+t))
def Mirror7 (n : Nat) : Prop := ∃ (hn : 0<n) (X Y : ZMod n → Bool),
    (∀ p, p.length ≤ 7 → deck hn X p=deck hn Y p) ∧
    (∃ p, p.length=8 ∧ deck hn X p≠deck hn Y p) ∧ ¬Cong hn X Y
def PosTable1 (n : Nat) : Prop := ∃ F : Factors, F.number=n ∧ F.positive
def Reconstructs (n j : Nat) := ∀ (hn : 0<n) (X Y : ZMod n → Bool),
    (∀ P : List Nat, P.length≤j → deck hn X P=deck hn Y P) → Cong hn X Y
def Mirror7Collision (n : ℕ) := ∃ (hn : 0<n) (X Y : Fin n → Bool),
    Construction.Same7 hn X Y ∧ ¬ Construction.Cong hn X Y
```

Here `moment n F xs` is the sum over $i<n$ of the product of `F x i` over the entries `x` of `xs`. The function `read` turns bits into the numbers 0 and 1 and extends them with period $n$. In these files `ZMod n` abbreviates `Fin n`. A term of type `Factors` is a factorization of $n$ with its odd primes sorted by exponent, and `Factors.positive` is the middle column of Table 1. The map `flip` reflects by $i\mapsto-1-i$, while this paper reflects by $x\mapsto-x$. The two conventions differ by a unit shift and give the same decks and the same congruence.

The four conclusions of `allNatural` say that $n$ is in the table if and only if there is a collision with a separating list of length eight, that this holds if and only if there is a collision, that seven points suffice exactly outside the table, and that eight points always suffice.

The proof uses the three standard axioms `propext`, `Classical.choice` and `Quot.sound`. The package has 217 Lean modules with 23444 lines. They build on Mathlib v4.37.1 at commit `58f6e1abecd1`. The Lean kernel and the independent checker nanoda accept the exported proof. For the declarations of the namespace `Classification` nanoda checks 38770 declarations, namely the 38159 constants reached by the proof and 611 recursors that the exporter adds with inductive types.

Three statements of this paper lie outside `allNatural` and rest on exact integer computation with the reduction in Section 2. They are the factorizations (A) and (O), the primitive column of Table 1, and the list of least orders. For odd $n$ the equivalence between (O) and a collision is also a Lean theorem, `FourierDeck.odd_complete`.

## 8 Five collisions in numbers

The program `verify.py` checks Section 2 and builds the words of Section 4 explicitly. It uses integers only. Table 3 shows the four smallest orders and the smallest odd order. Both words have the same number of ones. The next two columns give a list $P$ of eight offsets and the values $D_X(P)$ and $D_Y(P)$. The last column gives the largest number of ones that $X$ shares with a word congruent to $Y$. It is smaller than the number of ones, so the words are not congruent.

**Table 3. Collisions at the smallest orders**

| Order $m\cdot(guv)\cdot k$ | Ones | List $P$ | Values | Overlap |
|---|---|---|---|---|
| $2520=4\cdot(3\cdot3\cdot5)\cdot14$ | 777 | 0, 4, 1, 5, 2, 6, 38, 46 | 5 and 6 | 732 |
| $2880=4\cdot(3\cdot3\cdot5)\cdot16$ | 888 | 0, 4, 1, 5, 2, 6, 42, 50 | 1 and 2 | 843 |
| $3150=5\cdot(3\cdot3\cdot5)\cdot14$ | 1092 | 0, 5, 1, 6, 2, 7, 47, 57 | 11 and 12 | 1022 |
| $3600=5\cdot(3\cdot3\cdot5)\cdot16$ | 1248 | 0, 5, 1, 6, 2, 7, 52, 62 | 7 and 8 | 1168 |
| $121275=7\cdot(3\cdot3\cdot11)\cdot(5\cdot5\cdot7)$ | 20805 | 0, 7, 1, 8, 2, 9, 10, 17 | 634 and 633 | 19755 |

That all lists of length at most seven agree can be checked without running through them. Write $c_{XY}(t)=\sum_z X(t+z)Y(z)$. For $j\ge1$ the sum of $(D_X(P)-D_Y(P))^2$ over all lists $P$ of length $j$ with first offset 0 equals

$$2\sum_{t\in C_n}\bigl(c_{XX}(t)^j+c_{X\bar X}(t)^j+c_{YY}(t)^j+c_{Y\bar Y}(t)^j-2c_{XY}(t)^j-2c_{X\bar Y}(t)^j\bigr).$$

This sum is zero for $j=1,\ldots,7$ and positive for $j=8$ in all five cases.

## 9 Related work

Pattern counts up to rotation and reflection also occur in music theory. Collins [7] found two noncongruent sets of nine points on $C_{18}$ whose mirror decks agree through three. Mandereau, Ghisi, Amiot, Andreatta and Agon [8] studied decks up to reflection and gave a noncongruent pair on $C_{36}$ whose mirror decks agree through four.

Domina and Ceriotti [1] met the problem in the study of atom-centered structural descriptors. Their Table S1 lists noncongruent pairs on $C_{36}$, $C_{154}$, $C_{462}$ and $C_{20790}$ whose mirror decks agree through four, five, six and seven points. The pair on $C_{36}$ is the one of [8]. The other three are built by the two-axis construction that Section 4 refines. The last one gives $R(C_{20790})\ge8$. The order $20790=3\cdot6930$ is positive and not primitive.

The directed problem is older. Grünbaum and Moore [9] proved that, for rational-valued sequences with nonzero sum, the invariants through order six determine the sequence up to translation, and that order four suffices for odd $n$. Radcliffe and Scott [10] proved that the directed three-deck determines every subset of a cycle of prime length and almost every subset of $C_n$ as $n$ grows. Pebody studied finite abelian groups in [5] and odd cycles in [2]. Keleti and Kolountzakis [4] determined the orders for which the directed three-deck suffices. Pebody's conjecture is formalized in [3].

A search of arXiv, GitHub, Zenodo and DataCite on 2026-12-30 found no earlier classification of the mirror problem for all orders.

## References

1. M. Domina and M. Ceriotti. Using large language models to probe the limits of atom-centered structural descriptors. Table S1 and supplement, pp. 13 to 17, 2026. [arXiv 2607.26984v2](https://arxiv.org/abs/2607.26984v2)

2. L. Pebody. Reconstructing Odd Necklaces. Combinatorics, Probability and Computing 16(4), 503 to 514, 2007. [doi 10.1017/S0963548306007875](https://doi.org/10.1017/S0963548306007875)

3. Lean Proof of Pebody's Conjecture. Repository maintained by MatlabMonkey, commit c22f55f32732, 2026. [GitHub](https://github.com/MatlabMonkey/pebody-conjecture-lean/tree/c22f55f3273291dcfa0747d3aacaddbf7ced3491)

4. T. Keleti and M. N. Kolountzakis. On the determination of sets by their triple correlation in finite cyclic groups, 2006. [arXiv math/0603415](https://arxiv.org/abs/math/0603415)

5. L. Pebody. The reconstructibility of finite abelian groups. Combinatorics, Probability and Computing 13(6), 867 to 892, 2004. [doi 10.1017/S0963548303005807](https://doi.org/10.1017/S0963548303005807)

6. O. Babanskyy. Binary Reconstruction from the Fourth Deck. Preprint, 2026. [hexagonmath 2610.00616v1](https://hexagonmath.org/2610.00616v1)

7. N. Collins. Uniqueness of pitch class spaces, minimal bases and Z partners. In Diderot Forum on Mathematics and Music, Österreichische Computer Gesellschaft, Vienna, 63 to 77, 1999.

8. J. Mandereau, D. Ghisi, E. Amiot, M. Andreatta and C. Agon. Discrete phase retrieval in musical structures. Journal of Mathematics and Music 5(2), 99 to 116, 2011. [doi 10.1080/17459737.2011.608820](https://doi.org/10.1080/17459737.2011.608820)

9. F. A. Grünbaum and C. C. Moore. The use of higher-order invariants in the determination of generalized Patterson cyclotomic sets. Acta Crystallographica Section A 51(3), 310 to 323, 1995. [doi 10.1107/s0108767394009827](https://doi.org/10.1107/s0108767394009827)

10. A. J. Radcliffe and A. D. Scott. Reconstructing subsets of $\mathbb Z_n$. Journal of Combinatorial Theory, Series A 83(2), 169 to 187, 1998. [doi 10.1006/jcta.1998.2870](https://doi.org/10.1006/jcta.1998.2870)

11. G. H. Hardy and S. Ramanujan. The normal number of prime factors of a number $n$. Quarterly Journal of Mathematics 48, 76 to 92, 1917.

## AI disclosure

Large language models (Claude Opus, Gemini, and GPT/Codex) were used in proof search, exact-integer verification, Lean 4 formalization, and drafting. KΛRMA Research directed the research, set the verification standards, reviewed all results, and takes full responsibility for the content.
