theory Double_Reverse_Quadratic_Y1_Prefix
  imports Double_Reverse_Quadratic_Mask_Prefix.Double_Reverse_Quadratic_Mask_Prefix
    Double_Reverse_Quadratic_Y123_Source.Double_Reverse_Quadratic_Y123_Source
    Double_Reverse_Quadratic_Decimal_Prefix.Double_Reverse_Quadratic_Decimal_Prefix
    Double_Reverse_Height_Bits1.Double_Reverse_Height_Bits1
begin

lemma y1_mask_prefix: "int (height_prefix 1 999) = witness1_K"
  by (rule mask_certificate_prefix[OF witness1_scaled witness1_mask])

lemma y1_output_prefix:
  "(8)+(20*real y1_prefix_k-99*of_int witness1_K)/(5*10^999) \<le> quadratic_seed_output 1 0 2"
  "quadratic_seed_output 1 0 2 \<le> (8)+(20*real y1_prefix_k-99*of_int witness1_K+9)/(5*10^999)"
proof -
  have affine: "quadratic_seed_output 1 0 2 = 4*(2^1*sqrt 2)-(0)-198*height_mask 1"
    using quadratic_Y1_affine by simp
  have offset: "4*2-(0) = (8::real)" by (simp add: field_simps)
  note bounds = quadratic_mask_coupled_prefix[where i=1 and k=y1_prefix_k
      and m=witness1_K and I=2 and Q="0" and Y="quadratic_seed_output 1 0 2",
      OF affine y1_integer_prefix y1_mask_prefix]
  show "(8)+(20*real y1_prefix_k-99*of_int witness1_K)/(5*10^999) \<le> quadratic_seed_output 1 0 2"
    "quadratic_seed_output 1 0 2 \<le> (8)+(20*real y1_prefix_k-99*of_int witness1_K+9)/(5*10^999)"
    using bounds by (simp_all only: offset)
qed

ML \<open>
  val checked = @{thms y1_mask_prefix y1_output_prefix};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted quadratic output prefix";
\<close>
end
