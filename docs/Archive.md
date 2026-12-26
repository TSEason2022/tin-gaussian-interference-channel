# What is in release v1.0?

Shuo Tan and Syed A. Jafar · [Project on GitHub](https://github.com/TSEason2022/tin-gaussian-interference-channel) · [BibTeX](../CITATION.bib)

The version label **v1.0** belongs to the GitHub research record. The two Zenodo records have different DOIs. The earlier paper has its own arXiv identifier.

## Primary sources

1. **An Exact Universal Noisy-Interference Region in Reduced Parameters for the Two-User Gaussian Interference Channel.** [arXiv:2612.33640v1](https://arxiv.org/abs/2612.33640v1) · [DOI 10.48550/arXiv.2612.33640](https://doi.org/10.48550/arXiv.2612.33640) · [Versioned PDF](https://arxiv.org/pdf/2612.33640v1) · 20 December 2026. This is the source for the universal quarter disk.
2. **Treating Interference as Noise Beyond the Quarter Disk in the Two-User Gaussian Interference Channel.** [Zenodo 25643817](https://doi.org/10.5281/zenodo.25643817) · 26 December 2026. Use this preprint for the four main theorems, their proofs and the appendices.
3. **Lean 4 Formalization of Treating Interference as Noise Beyond the Quarter Disk in the Two-User Gaussian Interference Channel.** [Zenodo 25643783](https://doi.org/10.5281/zenodo.25643783) · 26 December 2026. The [source directory](../lean/) uses the descriptive module name `TIN.Theorems` for the main statements. It includes regenerated verification reports. The [release ZIP](https://github.com/TSEason2022/tin-gaussian-interference-channel/releases/download/v1.0/TIN-Lean.zip) packages this source tree separately from the deposited archive.

## Reading copies and original files

The [earlier PDF](../papers/arxiv-2612.33640v1.pdf) is the unmodified arXiv download. The [long paper](../papers/Tan-Jafar-Beyond-the-Quarter-Disk.pdf) adds its DOI beneath the title and links to the proof archive and this project in the acknowledgment. The original PDFs are available through the records above. The following digests identify those original downloads.

| Archival file | SHA-256 of the unmodified download |
|---|---|
| arXiv PDF, v1 | `28ca8d05c4930cd642da7a25a0f8226d7d7e63213f40faceb981ec76e154a44f` |
| Zenodo PDF | `20c900f0e5ea851be7bf94f9a14a8c38624df7f140f7d13b03a10a7fd9ac7a34` |
| Zenodo Lean ZIP | `2f6480a467bae54cfdf38db16e4f65d9154dfca47673e5400d9002acfc5f0c0c` |

## Checking a copy

The [repository manifest](../SHA256SUMS) lists every tracked file except itself. In a checkout of v1.0, run the following from the project root.

```sh
shasum -a 256 -c SHA256SUMS
(cd lean && shasum -a 256 -c SHA256SUMS)
```

The separately attached `SHA256SUMS` in [release v1.0](https://github.com/TSEason2022/tin-gaussian-interference-channel/releases/tag/v1.0) covers the two reading PDFs and the project Lean ZIP. Run the first command in a directory containing those three downloads and the release checksum file. GitHub’s automatically generated source archives contain the entire repository, including the reading PDFs, so their bytes differ from the Lean ZIP.

A matching digest verifies file identity. See the [verification record](Verification.md) for proof coverage and the [copyright notice](../LICENSE.md) for reuse terms.
