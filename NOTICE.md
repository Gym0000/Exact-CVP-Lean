# Source Notices

Unless otherwise noted in individual file headers, the Lean 4 source files in
this repository are released under the Apache License, Version 2.0 (see
[LICENSE](LICENSE)).

## Third-party and upstream attributions

1. **`src/ExactCVP/ReleaseAVWEndStatement.lean`**  
   Retains the original header:  
   `Copyright (c) 2026 Anthropic, PBC. All rights reserved.`  
   `Released under Apache 2.0 license as described in the file LICENSE.`  
   `SPDX-License-Identifier: Apache-2.0`

2. **`src/CvprLinfty/Layered/Proofs/WeakPrimeDensity.lean`**  
   Adapted from upstream Mathlib/Bertrand proof components carrying:  
   `Copyright (c) 2020 Patrick Stevens, released under the Apache 2.0 license.`  
   `Authors: Patrick Stevens, Bolton Bailey.`

3. **Vendored and adapted lattice, Gaussian, and RAM support modules**  
   - `vendor/linfty/` and `vendor/machine/` contain adapted subsets of
     `linfty-svp-lean` (Yiming Gao, arXiv:2611.00811, Apache-2.0) and finite
     rational preprocessing routines adapted from FasterSVP (`d8186b6`,
     Apache-2.0).
   - `vendor/base/` contains shared rational lattice, linear-algebra, LLL, and
     encoding modules adapted from `linfty-svp-lean` (Yiming Gao,
     arXiv:2611.00811, Apache-2.0), FasterSVP (`d8186b6`, Apache-2.0), and the
     RSA formalization (*Provable Recovery of RSA Private Exponents below
     $N^{11/42-\varepsilon}$*, Yiming Gao and Honggang Hu, IACR ePrint
     2026/1478, Apache-2.0).
   - `src/GDD/` retains the Apache-2.0 copyright notices of the corresponding
     GDD and FasterSVP formalization modules (`GDD/External/GFH/Packing.lean`,
     `GDD/Gaussian/Basic.lean`, `GDD/Gaussian/Fourier.lean`,
     `GDD/Gaussian/Poisson.lean`, `GDD/Lattice/Dual.lean`,
     `GDD/Sampling/Geometry.lean`, `GDD/Sampling/Reverse.lean`).
   - `vendor/rsa/` contains log-cost RAM program-composition and encoding
     modules together with their transitively imported specification and
     arithmetic definitions, adapted from the RSA formalization (Yiming Gao and
     Honggang Hu, IACR ePrint 2026/1478, Apache-2.0; excluding the third-party
     polynomial root-finding package).
