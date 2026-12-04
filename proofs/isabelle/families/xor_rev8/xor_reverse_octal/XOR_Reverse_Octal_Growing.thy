theory XOR_Reverse_Octal_Growing
  imports XOR_Reverse_Octal
begin

text \<open>The low multiplication inlet is zero. The former units digit
supplies the high outlet of the reflected multiplication. Its high bit
persists at the next units port when the leading middle bit is clear.\<close>

lemma xor_oct_growing_ports:
  fixes lo hi c :: nat
  assumes "lo < 8" "hi < 8" "c < 2" "lo div 4 = 1" "hi mod 4 < 2"
  shows "(2*lo+c) div 8 = 1" and "(lo XOR ((2*hi) mod 8)) div 4 = 1"
proof -
  have lows: "lo = 4 \<or> lo = 5 \<or> lo = 6 \<or> lo = 7"
    using assms by presburger
  have heads: "hi = 0 \<or> hi = 1 \<or> hi = 4 \<or> hi = 5"
    using assms by presburger
  have carries: "c = 0 \<or> c = 1" using assms by presburger
  show "(2*lo+c) div 8 = 1" using lows carries by (elim disjE; simp)
  show "(lo XOR ((2*hi) mod 8)) div 4 = 1" using lows heads by (elim disjE; simp)
qed

text \<open>The six series consist of the three physical low planes and
their three reflected high planes. Elimination around the directed cycle
gives the shared denominator. In characteristic two its last minus is plus.\<close>

lemma xor_oct_growing_resolvent:
  fixes a b c d e f u z a0 b0 c0 d0 e0 f0 :: "'r::comm_ring_1"
  assumes a: "(1-u)*a - u*z*f = a0"
    and f: "(1-u*z)*f - u*z*b = f0"
    and b: "(1-u)*b - u*d = b0"
    and d: "(1-u*z)*d - u*c = d0"
    and c: "(1-u)*c - u*e = c0"
    and e: "(1-u*z)*e - u*z*a = e0"
  shows "((1-u)^3*(1-u*z)^3-u^6*z^3)*a =
    (1-u)^2*(1-u*z)^3*a0 + u*z*(1-u)^2*(1-u*z)^2*f0 +
    u^2*z^2*(1-u)*(1-u*z)^2*b0 + u^3*z^2*(1-u)*(1-u*z)*d0 +
    u^4*z^2*(1-u*z)*c0 + u^5*z^2*e0"
proof -
  let ?k = "1-u"
  let ?l = "1-u*z"
  have "((?k^3*?l^3-u^6*z^3)*a) =
    ?k^2*?l^3*(?k*a-u*z*f) + u*z*?k^2*?l^2*(?l*f-u*z*b) +
    u^2*z^2*?k*?l^2*(?k*b-u*d) + u^3*z^2*?k*?l*(?l*d-u*c) +
    u^4*z^2*?l*(?k*c-u*e) + u^5*z^2*(?l*e-u*z*a)"
    by (simp add: numeral_eq_Suc power_Suc algebra_simps)
  then show ?thesis by (simp only: a f b d c e)
qed

ML \<open>
  val checked = @{thms xor_oct_growing_ports xor_oct_growing_resolvent};
  val _ = if null (Thm_Deps.all_oracles checked) andalso
    not (Thm_Deps.has_skip_proof checked) then ()
    else error "Growing octal source proof is unchecked";
\<close>

end
