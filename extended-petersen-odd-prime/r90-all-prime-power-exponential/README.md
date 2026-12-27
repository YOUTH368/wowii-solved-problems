# Exponential Class-1 families at all sufficiently large prime-power orders 1 mod 4

4 new Lean modules / 17 independently checked endpoints; 101 inherited modules / 526 historical checks in the two adjacent pinned R88/R89 source packages. All new source, compiled objects, and author and neutral logs are exact byte matches. 

R89 proved the literal odd/even default split is Class-1 for every odd prime power n=p^e≥9 with n≡1 (mod 4), and the exponential signed family for n≡1 (mod 8). R90 closes the odd-k case: protect the nonunit and its valuation partner (which is always below B=p^(e−1)). At each safe odd-key rank, exchange two unit lengths above B. An explicit rectangle of independent safe ranks avoids the special indices and collision in both odd-key cases k≡1 and 3 (mod 4). The literal connection set recovers its switch bits.

**Main endpoint:** CompositeAllPowerExponentialFamily.all_power_explicit_exponential_family. For every odd prime p≥3 and positive e, n=p^e≡1 (mod 4) and B=p^(e−1)≥200, an explicit family of at least 2^(floor(B/200)*floor(p/2)) distinct literal connection sets is constructed, each giving chromatic index (n+1)/2. This is exponential in n, even for fixed p, and does not claim enumeration of nonisomorphic graph classes. Both mod8 cases are covered. No external BFM, key or pairing hypothesis remains. The original unrestricted EPG conjecture is not solved.

Prior work: Horák–Rosa, Discrete Mathematics 299 (2005), 129–140, DOI 10.1016/j.disc.2005.03.023; 2024 workshop §3, arXiv:2411.10046; classical Bermond–Favaron–Mahéo Hamilton decomposition JCTB 46 (1989), 142–153. We do not claim novelty of these tools. No exact matching public full family was located in targeted searches of December 27; no private priority guarantee. AI-assisted research and independent AI Lean replay are not human peer review.

Reproduction: checkout this directory with adjacent R88/R89 packages; set LEAN_BIN (Lean 4.33.1) and MATHLIB_PACKAGES (pinned built packages) then ./replay.sh. 
