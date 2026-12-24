theory Double_Reverse_Quadratic_Mask_Prefix
  imports Double_Reverse_Quadratic_Prefix.Double_Reverse_Quadratic_Prefix
    Double_Reverse_Height_Stream.Double_Reverse_Height_Stream
begin

text \<open>The certified decimal mask is spliced into the shared coupled
prefix hull once. Individual output leaves supply their own source, mask and
affine identity; this lemma does not certify any witness by itself.\<close>

lemma quadratic_mask_coupled_prefix:
  fixes i k :: nat and m :: int and I Q Y :: real
  assumes affine: "Y = 4*(2^i*sqrt 2)-Q-198*height_mask i"
    and integer: "2^i*sqrt 2 = I + (real k+frac (10^999*(2^i*sqrt 2)))/10^999"
    and prefix: "int (height_prefix i 999) = m"
  shows "4*I-Q+(20*real k-99*of_int m)/(5*10^999) \<le> Y"
    "Y \<le> 4*I-Q+(20*real k-99*of_int m+9)/(5*10^999)"
proof -
  have cast: "of_int m = real (height_prefix i 999)"
    using prefix by simp
  have mask: "height_mask i =
    (of_int m+field_value (threshold5_digit \<circ> source_digit (10^999*(2^i*sqrt 2)))/10)/(10*10^999)"
    using mask_prefix_remainder[where i=i and n=999] by (simp only: cast)
  note bounds = coupled_prefix_real[where x="2^i*sqrt 2" and C="height_mask i" and Y=Y
      and Q=Q and I=I and k="real k" and m="of_int m" and n=999,
      OF affine integer mask]
  show "4*I-Q+(20*real k-99*of_int m)/(5*10^999) \<le> Y"
    "Y \<le> 4*I-Q+(20*real k-99*of_int m+9)/(5*10^999)"
    using bounds by blast+
qed

ML \<open>
  val checked = @{thms quadratic_mask_coupled_prefix};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted quadratic mask-prefix splice";
\<close>
end
