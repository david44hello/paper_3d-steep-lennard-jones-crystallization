# Cryptographic Timestamp Proof — paper_3d-steep-lennard-jones-crystallization (v2)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_3d-steep-lennard-jones-crystallization (v2)`
- **Proof Package Generated:** `2026-12-20 02:15:33 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `15f627d24da6683398a61ab444bbd88b56aa44affdca3ee5ae960345e34b3d4d`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-20 02:15:27 UTC** (signed by DigiCert, serial `0xC6585157C7A4B9CDC42161E3E241BEA6`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Confirmed in Bitcoin block #980866 at 2026-12-20 02:51:51 UTC** (block hash `000000000000000000014db7021c57d91315d900bcba2b42a1cd7e9ca732bb57`; cryptographically verified merkle root)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `3d_steep_lennard_jones_crystallization_v2.pdf` | 505,718 | `060e38cb885d218bf9d108dbe49371da44cbde48b21bb24ee25f31cadf1e7a49` |
| `3d_steep_lennard_jones_crystallization_v2.tex` | 93,721 | `b664eabaa67692248e595706b6f674cdd079fa3c18a962ec8b35cba803c99c00` |
| `SHA256SUMS` | 10,356 | `206ba43d97f5463f98ab1e20aa7f837d43ac9118a8c2e9366ab12994f4682e82` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `15f627d24da6683398a61ab444bbd88b56aa44affdca3ee5ae960345e34b3d4d`) at **`2026-12-20 02:15:27 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `3d_steep_lennard_jones_crystallization_v2.pdf.tsr` certifies `3d_steep_lennard_jones_crystallization_v2.pdf` (SHA-256 `060e38cb885d218bf9d108dbe49371da44cbde48b21bb24ee25f31cadf1e7a49`) at **`2026-12-20 02:15:27 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `15f627d24da6683398a61ab444bbd88b56aa44affdca3ee5ae960345e34b3d4d`) — **Confirmed in Bitcoin block #980866 at `2026-12-20 02:51:51 UTC`** (block `000000000000000000014db7021c57d91315d900bcba2b42a1cd7e9ca732bb57`).
- **OpenTimestamps (`.ots`):** `3d_steep_lennard_jones_crystallization_v2.pdf.ots` certifies `3d_steep_lennard_jones_crystallization_v2.pdf` (SHA-256 `060e38cb885d218bf9d108dbe49371da44cbde48b21bb24ee25f31cadf1e7a49`) — **Confirmed in Bitcoin block #980866 at `2026-12-20 02:51:51 UTC`** (block `000000000000000000014db7021c57d91315d900bcba2b42a1cd7e9ca732bb57`).

## Public Links & Third-Party Web Archives
- **GitHub:** https://github.com/david44hello/paper_3d-steep-lennard-jones-crystallization/tree/v2
- **Wayback Machine** (`https://github.com/david44hello/paper_3d-steep-lennard-jones-crystallization/tree/v2`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_3d-steep-lennard-jones-crystallization`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_3d-steep-lennard-jones-crystallization (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `3d_steep_lennard_jones_crystallization_v2.pdf` and `3d_steep_lennard_jones_crystallization_v2.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
