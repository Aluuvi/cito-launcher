@echo off
rem Builds Cito Client from CitoClient.cs with the compiler that is already part of Windows.
cd /d "%~dp0"
"%WINDIR%\Microsoft.NET\Framework64\v4.0.30319\csc.exe" /nologo /target:winexe /win32icon:cito.ico /out:CitoClient-mine.exe /r:System.dll /r:System.Core.dll /r:System.Drawing.dll /r:System.Windows.Forms.dll CitoClient.cs
if errorlevel 1 (echo Something went wrong. The message is above.) else (echo Done. Your own copy is CitoClient-mine.exe)
pause
